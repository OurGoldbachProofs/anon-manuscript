import TutteFlowBoundaryPotentialSystems.TfbPairDefs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Tfb

variable {V E I J : Type}

/-- A vertex labelling constant on the fibres of a partition. -/
def FibreLabel (p : V → I) (f : V → ZMod 2) : Prop :=
  ∀ x y, p x = p y → f x = f y

/-- The common coarsening is represented by all shared binary labellings. -/
noncomputable def sharedBits (p : V → I) (q : V → J) (x : V)
    (f : {f : V → ZMod 2 // FibreLabel p f ∧ FibreLabel q f}) : ZMod 2 :=
  f.val x

theorem sharedBits_left (p : V → I) (q : V → J) (x y : V) (h : p x = p y) :
    sharedBits p q x = sharedBits p q y :=
  funext fun f => f.property.1 x y h

theorem sharedBits_right (p : V → I) (q : V → J) (x y : V) (h : q x = q y) :
    sharedBits p q x = sharedBits p q y :=
  funext fun f => f.property.2 x y h

/-- Store one difference per occupied block intersection, and one reference
value per common component. These data recover the two labellings. -/
noncomputable def pairCode (p : V → I) (q : V → J)
    (a : (I → ZMod 2) × (J → ZMod 2)) :
    (Set.range (fun x => (p x, q x)) → ZMod 2) × (Set.range (sharedBits p q) → ZMod 2) :=
  (fun z => a.1 z.val.1 - a.2 z.val.2,
   fun z => a.1 (p (Classical.choose z.property)))

theorem pairCode_injective (p : V → I) (q : V → J)
    (hp : Function.Surjective p) (hq : Function.Surjective q) :
    Function.Injective (pairCode p q) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ eq
  have rel (x : V) : a (p x) - c (p x) = b (q x) - d (q x) := by
    have r : a (p x) - b (q x) = c (p x) - d (q x) :=
      congrFun (congrArg Prod.fst eq) (Set.rangeFactorization (fun v => (p v, q v)) x)
    rw [← sub_add_cancel (a (p x)) (b (q x)), r]
    abel
  let f := fun x => a (p x) - c (p x)
  have hf : FibreLabel p f ∧ FibreLabel q f := by
    constructor
    · intro x y h
      simp [f, h]
    · intro x y h
      unfold f
      rw [rel x, rel y, h]
  have ac : a = c := by
    funext i
    obtain ⟨x,rfl⟩ := hp i
    let z := Set.rangeFactorization (sharedBits p q) x
    have hz : sharedBits p q (Classical.choose z.property) = sharedBits p q x :=
      Classical.choose_spec z.property
    have h0 : a (p (Classical.choose z.property)) = c (p (Classical.choose z.property)) :=
      congrFun (congrArg Prod.snd eq) z
    have h1 : f (Classical.choose z.property) = f x := congrFun hz ⟨f, hf⟩
    exact sub_eq_zero.mp (h1.symm.trans (sub_eq_zero.mpr h0))
  have bd : b = d := by
    funext j
    obtain ⟨x,rfl⟩ := hq j
    exact sub_eq_zero.mp ((rel x).symm.trans (sub_eq_zero.mpr (congrFun ac (p x))))
  rw [ac, bd]

theorem partition_uncross [Fintype V] [Fintype I] [Fintype J]
    (p : V → I) (q : V → J) (hp : Function.Surjective p) (hq : Function.Surjective q) :
    ∃ (M N : Type) (_ : Fintype M) (_ : Fintype N) (m : V → M) (n : V → N),
      Function.Surjective m ∧ Function.Surjective n ∧
      (∀ x y, p x = p y → q x = q y → m x = m y) ∧
      (∀ x y, p x = p y → n x = n y) ∧ (∀ x y, q x = q y → n x = n y) ∧
      Fintype.card I + Fintype.card J ≤ Fintype.card M + Fintype.card N := by
  classical
  let r := fun x => (p x, q x)
  let s := sharedBits p q
  let := Fintype.ofFinite (Set.range r)
  let := Fintype.ofFinite (Set.range s)
  refine ⟨_, _, inferInstanceAs (Fintype (Set.range r)), inferInstanceAs (Fintype (Set.range s)),
    Set.rangeFactorization r, Set.rangeFactorization s,
    Set.rangeFactorization_surjective, Set.rangeFactorization_surjective,
    fun x y h k => Subtype.ext (Prod.ext h k),
    fun x y h => Subtype.ext (sharedBits_left p q x y h),
    fun x y h => Subtype.ext (sharedBits_right p q x y h), ?_⟩
  have h := Fintype.card_le_of_injective _ (pairCode_injective p q hp hq)
  simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, ← pow_add] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

theorem not_crosses_iff (s : Finset V) (p : V → I) :
    ¬ Crosses s p ↔ ∀ x ∈ s, ∀ y ∈ s, p x = p y := by
  simp [Crosses]

theorem crossings_uncross_strict {M N : Type} [Fintype E]
    (A : E → Finset V) (p : V → I) (q : V → J) (m : V → M) (n : V → N)
    (hm : ∀ x y, p x = p y → q x = q y → m x = m y)
    (hnp : ∀ x y, p x = p y → n x = n y) (hnq : ∀ x y, q x = q y → n x = n y)
    (e : E) (he : Crosses (A e) p) (hf : Crosses (A e) q) (hg : ¬ Crosses (A e) n) :
    crossings A m + crossings A n < crossings A p + crossings A q := by
  classical
  simp only [crossings, Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_lt_sum
  · intro i _
    by_cases h : Crosses (A i) p
    · by_cases k : Crosses (A i) q
      · simp only [h, k, ite_true]
        split_ifs <;> decide
      · have u : ¬ Crosses (A i) n := (not_crosses_iff _ _).mpr fun x hx y hy =>
          hnq x y ((not_crosses_iff _ _).mp k x hx y hy)
        simp only [h, k, u, ite_true, ite_false]
        split <;> decide
    · have u : ¬ Crosses (A i) n := (not_crosses_iff _ _).mpr fun x hx y hy =>
        hnp x y ((not_crosses_iff _ _).mp h x hx y hy)
      by_cases k : Crosses (A i) q
      · simp only [h, k, u, ite_true, ite_false]
        split <;> decide
      · have w : ¬ Crosses (A i) m := (not_crosses_iff _ _).mpr fun x hx y hy =>
          hm x y ((not_crosses_iff _ _).mp h x hx y hy) ((not_crosses_iff _ _).mp k x hx y hy)
        simp [h, k, u, w]
  · refine ⟨e, Finset.mem_univ _, ?_⟩
    simp only [he, hf, hg, ite_true, ite_false]
    split <;> decide

variable [Fintype E] [DecidableEq V]

/-- Failure after deleting one incidence exposes a tight partition whose
only lost crossing is the edited edge. -/
theorem tight_erase_obstruction [Fintype V] [DecidableEq E] (A : E → Finset V)
    (t : ℕ) (h : PartitionBound A t) (e : E) (x : V)
    (bad : ¬ PartitionBound (Function.update A e ((A e).erase x)) t) :
    ∃ (I : Type) (_ : Fintype I) (p : V → I), Function.Surjective p ∧
      crossings A p = t * (Fintype.card I - 1) ∧ Crosses (A e) p ∧ ¬ Crosses ((A e).erase x) p := by
  classical
  unfold PartitionBound at bad
  push Not at bad
  obtain ⟨I, i, p, hp, lt⟩ := bad
  have low := h I p hp
  let S := Finset.univ.erase e
  let k := ∑ j ∈ S, if Crosses (A j) p then 1 else 0
  have count (u : Finset V) : crossings (Function.update A e u) p =
      k + if Crosses u p then 1 else 0 := by
    rw [crossings, Finset.card_filter, ← Finset.sum_erase_add _ _ (Finset.mem_univ e)]
    rw [Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have original := count (A e)
  rw [Function.update_eq_self] at original
  rw [count] at lt
  refine ⟨I, i, p, hp, ?_⟩
  by_cases ha : Crosses (A e) p <;> by_cases hb : Crosses ((A e).erase x) p <;>
    simp [ha, hb] at original lt ⊢ <;> omega

/-- Among any two distinct vertices of an edge of size at least three,
at least one incidence can be deleted without loss of the partition bound. -/
theorem pair_erase_choice [Fintype V] [DecidableEq E] (A : E → Finset V) (t : ℕ)
    (h : PartitionBound A t) (e : E) (x y z : V)
    (hz : z ∈ A e) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    PartitionBound (Function.update A e ((A e).erase x)) t ∨
      PartitionBound (Function.update A e ((A e).erase y)) t := by
  classical
  by_contra! bad
  obtain ⟨P, instP, p, hp, ep, cp, dp⟩ := tight_erase_obstruction A t h e x bad.1
  obtain ⟨Q, instQ, q, hq, eq, cq, dq⟩ := tight_erase_obstruction A t h e y bad.2
  obtain ⟨M, N, instM, instN, m, n, fm, fn, hm, hnp, hnq, le⟩ := partition_uncross p q hp hq
  have same (v : V) (hv : v ∈ A e) : n v = n z := by
    by_cases vx : v = x
    · exact hnq v z ((not_crosses_iff _ _).mp dq v
        (Finset.mem_erase.mpr ⟨vx ▸ xy, hv⟩) z (Finset.mem_erase.mpr ⟨yz.symm, hz⟩))
    · exact hnp v z ((not_crosses_iff _ _).mp dp v
        (Finset.mem_erase.mpr ⟨vx, hv⟩) z (Finset.mem_erase.mpr ⟨xz.symm, hz⟩))
  have dn : ¬ Crosses (A e) n := (not_crosses_iff _ _).mpr fun u hu v hv =>
    (same u hu).trans (same v hv).symm
  have lt := crossings_uncross_strict A p q m n hm hnp hnq e cp cq dn
  have posP : 0 < Fintype.card P := Fintype.card_pos_iff.mpr ⟨p z⟩
  have posQ : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨q z⟩
  have le' : Fintype.card P - 1 + (Fintype.card Q - 1) ≤
      Fintype.card M - 1 + (Fintype.card N - 1) := by omega
  have sum := Nat.mul_le_mul_left t le'
  rw [Nat.mul_add, Nat.mul_add, ← ep, ← eq] at sum
  exact lt.not_ge (sum.trans (Nat.add_le_add (h M m fm) (h N n fn)))

/-- Pick one pair in every indexed edge, retaining the all-partitions bound
simultaneously. The edge indices need not have distinct vertex sets. -/
theorem pair_select [Fintype V] (A : E → Finset V) (t : ℕ)
    (sz : ∀ e, 2 ≤ (A e).card) (h : PartitionBound A t) :
    ∃ a b : E → V, (∀ e, a e ∈ A e ∧ b e ∈ A e ∧ a e ≠ b e) ∧
      PartitionBound (fun e => {a e, b e}) t := by
  classical
  let good := fun B : E → Finset V =>
    (∀ e, 2 ≤ (B e).card ∧ B e ⊆ A e) ∧ PartitionBound B t
  let S := Finset.univ.filter good
  have ne : S.Nonempty :=
    ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e => ⟨sz e, Finset.Subset.refl _⟩, h⟩⟩
  obtain ⟨B,hB,minimal⟩ := Finset.exists_min_image S (fun B => ∑ i, (B i).card) ne
  obtain ⟨size, valid⟩ := (Finset.mem_filter.mp hB).2
  have two (e : E) : (B e).card = 2 := by
    have low := (size e).1
    by_contra bad
    have high : 2 < (B e).card := by omega
    obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := Finset.two_lt_card.mp high
    have smaller (v : V) (hv : v ∈ B e)
        (keep : PartitionBound (Function.update B e ((B e).erase v)) t) : False := by
      let C := Function.update B e ((B e).erase v)
      have sc : C e = (B e).erase v := Function.update_self _ _ _
      have cc : (C e).card = (B e).card - 1 := by rw [sc, Finset.card_erase_of_mem hv]
      have hg : C ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, keep⟩
        intro i
        by_cases ie : i = e
        · subst i
          refine ⟨by omega, ?_⟩
          rw [sc]
          exact (Finset.erase_subset _ _).trans (size e).2
        · rw [show C i = B i from Function.update_of_ne ie _ _]
          exact size i
      apply (minimal C hg).not_gt
      refine Finset.sum_lt_sum ?_ ⟨e, Finset.mem_univ _, ?_⟩
      · intro i _
        by_cases ie : i = e
        · subst i
          exact cc.le.trans (Nat.sub_le _ _)
        · rw [show C i = B i from Function.update_of_ne ie _ _]
      · exact cc.le.trans_lt (Nat.sub_lt (by omega) (by decide))
    exact (pair_erase_choice B t valid e x y z hz xy xz yz).elim (smaller x hx) (smaller y hy)
  choose a b hab eq using fun e => Finset.card_eq_two.mp (two e)
  refine ⟨a,b,?_,?_⟩
  · intro e
    have sub := (size e).2
    rw [eq e] at sub
    exact ⟨sub (by simp), sub (by simp), hab e⟩
  · rw [← show B = fun e => {a e, b e} from funext eq]
    exact valid

end Tfb
