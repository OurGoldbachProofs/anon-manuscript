module

public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

noncomputable section

namespace SymmetricTableauxAndCodingBounds.Paths

open Finset Equiv

variable {I V P R : Type*} [LinearOrder V] [CommRing R]

/-- Local cutting laws at a common vertex. The two weights include endpoint tests. -/
structure Switch (visit : V → P → Prop) (w : I → I → P → R) where
  cut : V → P → P → P
  before : ∀ {v p q}, visit v p → visit v q → ∀ u ≤ v, visit u (cut v p q) ↔ visit u p
  twice : ∀ {v p q}, visit v p → visit v q → cut v (cut v p q) (cut v q p) = p
  factor : ∀ {v p q}, visit v p → visit v q → ∀ a b c d,
    w a d (cut v p q) * w b c (cut v q p) = w a c p * w b d q

abbrev System (I P : Type*) := Perm I × (I → P)

def signed [Fintype I] [DecidableEq I] (w : I → I → P → R) (s : System I P) : R :=
  (Perm.sign s.1 : ℤ) * ∏ i, w i (s.1 i) (s.2 i)

def clash (S : I → Prop) : Prop := ∃ z : I × I, z.1 ≠ z.2 ∧ S z.1 ∧ S z.2

def pair (S : I → Prop) (h : clash S) : I × I := Classical.choose h

lemma hit (S : I → Prop) (h : clash S) :
    (pair S h).1 ≠ (pair S h).2 ∧ S (pair S h).1 ∧ S (pair S h).2 :=
  Classical.choose_spec h

def atNode (visit : V → P → Prop) (v : V) (s : System I P) (i : I) : Prop := visit v (s.2 i)

def avoids (visit : V → P → Prop) (t : Finset V) (s : System I P) : Prop :=
  ∀ u ∈ t, ¬clash (atNode visit u s)

variable {visit : V → P → Prop} {w : I → I → P → R}

variable [DecidableEq I]

def flipAt (L : Switch visit w) (v : V) (s : System I P) (z : I × I) : System I P :=
  (s.1 * swap z.1 z.2, fun i =>
    if i = z.1 then L.cut v (s.2 z.1) (s.2 z.2)
    else if i = z.2 then L.cut v (s.2 z.2) (s.2 z.1) else s.2 i)

lemma prefix_fixed (L : Switch visit w) (v : V) (s : System I P) {a b : I}
    (ha : atNode visit v s a) (hb : atNode visit v s b) {u : V} (hu : u ≤ v) :
    atNode visit u (flipAt L v s (a,b)) = atNode visit u s := by
  funext i
  apply propext
  simp only [atNode, flipAt]
  split_ifs with h g
  · subst i
    exact L.before ha hb u hu
  · subst i
    exact L.before hb ha u hu
  · rfl

lemma twice_fixed (L : Switch visit w) (v : V) (s : System I P) {a b : I}
    (hne : a ≠ b) (ha : atNode visit v s a) (hb : atNode visit v s b) :
    flipAt L v (flipAt L v s (a,b)) (a,b) = s := by
  apply Prod.ext
  · ext i
    simp [flipAt]
  · funext i
    by_cases hi : i = a
    · subst i
      simpa [flipAt, hne.symm] using L.twice ha hb
    by_cases hj : i = b
    · subst i
      simpa [flipAt, hne.symm] using L.twice hb ha
    simp [flipAt, hi, hj]

lemma sign_reversed [Fintype I] (L : Switch visit w) (v : V) (s : System I P) {a b : I}
    (hne : a ≠ b) (ha : atNode visit v s a) (hb : atNode visit v s b) :
    signed w (flipAt L v s (a,b)) = -signed w s := by
  let r := flipAt L v s (a,b)
  have e : (∏ i, w i (r.1 i) (r.2 i)) = ∏ i, w i (s.1 i) (s.2 i) := by
    rw [← prod_mul_prod_compl {a,b}, ← prod_mul_prod_compl {a,b}
      (fun i => w i (s.1 i) (s.2 i)), prod_pair hne, prod_pair hne]
    congr 1
    · simpa [r, flipAt, hne.symm] using L.factor ha hb a b (s.1 a) (s.1 b)
    · refine prod_congr rfl fun i hi => ?_
      simp at hi
      simp [r, flipAt, hi.1, hi.2, swap_apply_of_ne_of_ne hi.1 hi.2]
  change signed w r = _
  unfold signed
  rw [e]
  simp [r, flipAt, Perm.sign_swap hne]

lemma flip_ne (L : Switch visit w) (v : V) (s : System I P) {a b : I} (hne : a ≠ b) :
    flipAt L v s (a,b) ≠ s := by
  intro h
  have e := congrArg (fun y : System I P => y.1 a) h
  exact hne (s.1.injective (by simpa [flipAt] using e.symm))

open scoped Classical
variable [Fintype I]

lemma cancel_vertex [Fintype P] (L : Switch visit w) (t : Finset V) (v : V)
    (hv : ∀ u ∈ t, u ≤ v) :
    ∑ s : System I P with avoids visit t s ∧ clash (atNode visit v s), signed w s = 0 := by
  let S := fun s : System I P => atNode visit v s
  let bad := univ.filter fun s => avoids visit t s ∧ clash (S s)
  have cond : ∀ s ∈ bad, avoids visit t s ∧ clash (S s) :=
    fun _ h => (mem_filter.mp h).2
  let z := fun s h => pair (S s) (cond s h).2
  let g := fun s h => flipAt L v s (z s h)
  have spec : ∀ s (h : s ∈ bad), (z s h).1 ≠ (z s h).2 ∧
      S s (z s h).1 ∧ S s (z s h).2 := fun _ h => hit _ (cond _ h).2
  have same (s) (h : s ∈ bad) (u) (hu : u ≤ v) :
      atNode visit u (g s h) = atNode visit u s :=
    prefix_fixed L v s (spec s h).2.1 (spec s h).2.2 hu
  refine sum_involution (s := bad) (f := signed w) g ?_ ?_ ?_ ?_
  · intro s h
    obtain ⟨ne, ha, hb⟩ := spec s h
    exact (congrArg (signed w s + ·) (sign_reversed L v s ne ha hb)).trans (add_neg_cancel _)
  · exact fun s h _ => flip_ne L v s (spec s h).1
  · intro s h
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · intro u hu
      rw [same s h u (hv u hu)]
      exact (cond s h).1 u hu
    · change clash (atNode visit v (g s h))
      rw [same s h v le_rfl]
      exact (cond s h).2
  · intro s h
    have samePair (h' : g s h ∈ bad) : z (g s h) h' = z s h := by
      have he : S (g s h) = S s := same s h v le_rfl
      unfold z
      exact (show ∀ (A B : I → Prop) (_ : A = B) (p : clash A) (q : clash B),
        pair A p = pair B q from by rintro A _ rfl _ _; rfl) _ _ he _ _
    have h' : g s h ∈ bad := by
      refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
      · intro u hu
        rw [same s h u (hv u hu)]
        exact (cond s h).1 u hu
      · change clash (atNode visit v (g s h))
        rw [same s h v le_rfl]
        exact (cond s h).2
    change flipAt L v (g s h) (z (g s h) h') = _
    rw [samePair h']
    exact twice_fixed L v s (spec s h).1 (spec s h).2.1 (spec s h).2.2

lemma restrict_nodes [Fintype P] (L : Switch visit w) (t : Finset V) :
    ∑ s : System I P with avoids visit t s, signed w s = ∑ s, signed w s := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    by_cases h : t.Nonempty
    · let v := t.max' h
      have hv : v ∈ t := t.max'_mem h
      have e : (univ.filter (avoids visit t) : Finset (System I P)) =
          (univ.filter (avoids visit (t.erase v))).filter (fun s => ¬clash (atNode visit v s)) := by
        ext s
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · exact fun g => ⟨fun i hi => g i (mem_of_mem_erase hi), g v hv⟩
        · rintro ⟨g, u⟩ i hi
          by_cases a : i = v
          · exact a.symm ▸ u
          exact g i (mem_erase.mpr ⟨a, hi⟩)
      rw [e, ← ih _ (erase_ssubset hv)]
      have c := sum_filter_add_sum_filter_not (univ.filter (avoids visit (t.erase v)))
        (fun s => clash (atNode visit v s)) (signed w)
      rw [filter_filter, cancel_vertex L _ v (fun u hu =>
        le_max' t u (mem_of_mem_erase hu)), zero_add] at c
      exact c
    · simp [not_nonempty_iff_eq_empty.mp h, avoids]

/-- Determinantal cancellation. The largest vertex is removed last, so the
pairing always uses the first intersection in the prescribed order. -/
theorem lgv [Fintype P] [Fintype V] (L : Switch visit w) :
    (Matrix.of fun i j => ∑ p, w i j p).det =
    ∑ s : System I P with avoids visit univ s, signed w s := by
  rw [restrict_nodes L, ← Matrix.det_transpose, Matrix.det_apply', Fintype.sum_prod_type]
  simp only [Matrix.transpose_apply, Matrix.of_apply, Fintype.prod_sum, signed, mul_sum]

end SymmetricTableauxAndCodingBounds.Paths
