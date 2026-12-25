import TwistCompatibility.Upstream.FourierBlock
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
open Matrix Finset
open scoped Classical
noncomputable section
namespace TwistCompatibility.Upstream.Frequency
variable {K : Type} [Field K] [CharP K 2]
  {n m k : ℕ}

open TwistCompatibility.Upstream.Graph
variable (D : Data K k)

def coef (i : Fin k) (a : Fin 2) := D.C i (Pi.single a 1) 0 + D.C i (Pi.single a 1) 1

def sqpart (i : Fin k) (a : Fin 2) (x z : K) :=
  D.e i * D.C i (Pi.single a 1) 0 * D.C i (Pi.single a 1) 1 * x^2 +
    (coef D i a * z + (D.s i * coef D i a + D.e i * D.C i (Pi.single a 1) 1)*x)^2

lemma sqadd (i : Fin k) (a : Fin 2) (x z y w : K) :
    sqpart D i a (x+y) (z+w) = sqpart D i a x z + sqpart D i a y w := by
  unfold sqpart
  rw [add_pow_char, mul_add (coef D i a), mul_add _ x y,
    add_add_add_comm, add_pow_char]
  ring

lemma coords {K : Type} [Field K] (D : Data K k) (i : Fin k) (v : V K) (a : Fin 2) :
    D.C i v a = v 0 * D.C i (Pi.single 0 1) a + v 1 * D.C i (Pi.single 1 1) a := by
  have h : v = v 0 • (Pi.single 0 1 : V K) + v 1 • (Pi.single 1 1 : V K) := by
    ext j; fin_cases j <;> simp
  conv_lhs => rw [h, map_add, map_smul, map_smul]
  rfl

lemma quad (i : Fin k) (v u : V K) (x y z w l r : K)
    (h0 : v 0 = x) (h1 : v 1 = y) (hu : u 0 = z+l) (hv : u 1 = w+r) :
    quadric (D.s i) (D.e i) (D.C i v) (D.C i u) =
      x*(w+r) + y*(z+l) + D.e i*x*y + sqpart D i 0 x z + sqpart D i 1 y w +
      (coef D i 0*l)^2 + (coef D i 1*r)^2 := by
  have h := D.symp i (Pi.single 0 1) (Pi.single 1 1)
  simp [pair] at h
  rw [quadric, D.symp]
  simp only [pair, coords D i v, coords D i u, h0,h1,hu,hv, sqpart, coef]
  simp only [add_pow_char, mul_pow]
  linear_combination D.e i*x*y*h

structure Blocks (D : Data K k) (n m : ℕ) where
  i : Fin n → Fin k
  j : Fin m → Fin k
  G : Matrix (Fin n) (Fin n) K
  B : Matrix (Fin m) (Fin n) K
  hi : ∀ a, D.e (i a) = 1
  hj : ∀ b, D.e (j b) = 0

namespace Blocks
variable {D} (L : Blocks D n m)

def model : Model K n m where
  G := L.G
  B := L.B
  α := fun a => coef D (L.i a) 0
  β := fun a => coef D (L.i a) 1
  F := fun x a => sqpart D (L.i a) 0 (x a) ((L.G *ᵥ x) a)
  G₂ :=
    { toFun := fun y a => sqpart D (L.i a) 1 (y a) ((L.G *ᵥ y) a)
      map_zero' := by ext; simp [sqpart]
      map_add' := by intros; ext; simp [mulVec_add, sqadd] }
  H := fun x b => sqpart D (L.j b) 0 (x := 0) ((L.B *ᵥ x) b)
  J :=
    { toFun := fun y b => sqpart D (L.j b) 1 0 ((L.B *ᵥ y) b)
      map_zero' := by ext; simp [sqpart]
      map_add' := by intros; ext; simp [mulVec_add, sqpart, mul_add, add_pow_char] }

lemma front_zero (a : Fin n) (x y : Col K n) (u v : Col K m) (f g : V K)
    (hf : f 0 = x a) (hf' : f 1 = y a)
    (hg : g 0 = (L.G *ᵥ x) a + (L.Bᵀ *ᵥ u) a)
    (hg' : g 1 = (L.G *ᵥ y) a + (L.Bᵀ *ᵥ v) a)
    (he : quadric (D.s (L.i a)) (D.e (L.i a)) (D.C (L.i a) f) (D.C (L.i a) g) = 0) :
    L.model.front x y u v a = 0 := by
  rw [quad D _ f g _ _ _ _ _ _ hf hf' hg hg', L.hi, one_mul] at he
  exact he

lemma back_zero (b : Fin m) (x y : Col K n) (u v : Col K m) (f g : V K)
    (hf : f 0 = u b) (hf' : f 1 = v b)
    (hg : g 0 = (L.B *ᵥ x) b) (hg' : g 1 = (L.B *ᵥ y) b)
    (hs : D.s (L.j b) = 0)
    (he : quadric (D.s (L.j b)) (D.e (L.j b)) (D.C (L.j b) f) (D.C (L.j b) g) = 0) :
    L.model.back x y u v b = 0 := by
  rw [quad D _ f g _ _ _ _ 0 0 hf hf' (hg.trans (add_zero _).symm)
    (hg'.trans (add_zero _).symm)] at he
  simpa [Model.back, model, sqpart, L.hj, hs] using he
end Blocks

section
variable {K : Type} [Field K] {D : Data K k} {S : Finset (Fin k)}
abbrev Idx (S : Finset (Fin k)) := Bool × ↥S

def value (p : D.Copies S) (i : Idx S) : V K :=
  (if i.1 then p.val.1 else p.val.2) i.2

def output (p : D.Copies S) (i : Idx S) : V K :=
  row (D.W i.2) (if i.1 then p.val.1 else p.val.2)

def mat (D : Data K k) (i j : Idx S) :=
  if i.1 = j.1 then D.W i.2 j.2 else 0

lemma support_sum (l : Fin k → K) (v : Fin k → V K) (h : D.OnSupport S v) (a : Fin 2) :
    row l v a = ∑ i : ↥S, l i * v i a := by
  simp only [Graph.row, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change _ = ∑ i ∈ S.attach, l i * v i a
  rw [sum_attach S (fun i => l i * v i a)]
  exact (sum_subset (subset_univ S) fun i _ hi => by rw [h.1 i hi]; simp).symm

lemma output_sum (p : D.Copies S) (i : Idx S) (a : Fin 2) :
    output p i a = ∑ j : Idx S, mat D i j * value p j a := by
  rcases i with ⟨b,i⟩
  cases b <;> simp [Fintype.sum_prod_type, mat, value, output,
    support_sum _ _ p.property.1, support_sum _ _ p.property.2.1]

lemma value_quad (p : D.Copies S) (i : Idx S) :
    quadric (D.s i.2) (D.e i.2) (D.C i.2 (value p i)) (D.C i.2 (output p i)) = 0 ∧
    (D.e i.2 = 0 → output p i ≠ 0) := by
  rcases i with ⟨b,i⟩
  cases b
  · exact p.property.2.1.2 i i.property
  · exact p.property.1.2 i i.property

lemma value_inj (p q : D.Copies S) (h : ∀ i, value p i = value q i) : p = q := by
  apply Subtype.ext
  apply Prod.ext
  · funext i
    by_cases hi : i ∈ S
    · exact h (true, ⟨i,hi⟩)
    · exact (p.property.1.1 i hi).trans (q.property.1.1 i hi).symm
  · funext i
    by_cases hi : i ∈ S
    · exact h (false, ⟨i,hi⟩)
    · exact (p.property.2.1.1 i hi).trans (q.property.2.1.1 i hi).symm

structure Layout (D : Data K k) (S : Finset (Fin k)) (n m : ℕ) where
  E : Fin n ⊕ Fin m ≃ Idx S
  on : ∀ i, D.e (E (.inl i)).2 = 1
  off : ∀ j, D.e (E (.inr j)).2 = 0

namespace Layout
variable (L : Layout D S n m)

def blocks : Blocks D n m where
  i := fun i => (L.E (.inl i)).2
  j := fun j => (L.E (.inr j)).2
  G := Matrix.of fun i j => mat D (L.E (.inl i)) (L.E (.inl j))
  B := Matrix.of fun i j => mat D (L.E (.inr i)) (L.E (.inl j))
  hi := L.on
  hj := L.off

def X (p : D.Copies S) (a : Fin 2) : Col K n := fun i => value p (L.E (.inl i)) a
def U (p : D.Copies S) (a : Fin 2) : Col K m := fun i => value p (L.E (.inr i)) a

def pack (p : D.Copies S) : Args K n m := (L.X p 0, L.X p 1, L.U p 0, L.U p 1)

lemma injective : Function.Injective L.pack := by
  intro p q h
  simp only [pack, Prod.mk.injEq] at h
  apply value_inj
  intro i
  obtain ⟨i,rfl⟩ := L.E.surjective i
  funext a
  cases i with
  | inl i =>
    fin_cases a
    · exact congrFun h.1 i
    · exact congrFun h.2.1 i
  | inr i =>
    fin_cases a
    · exact congrFun h.2.2.1 i
    · exact congrFun h.2.2.2 i

lemma total_zero (p : D.Copies S) (a : Fin 2) : ∑ i, L.X p a i = 0 := by
  have h : (∑ i : Idx S, D.e i.2 * value p i a) = 0 := by
    have he := congrFun p.property.2.2 a
    rw [Pi.add_apply, support_sum _ _ p.property.1, support_sum _ _ p.property.2.1] at he
    simpa [Fintype.sum_prod_type, Fintype.sum_bool, value] using he
  rw [← Equiv.sum_comp L.E, Fintype.sum_sum_type] at h
  simpa [X, L.on, L.off] using h

lemma bottom (hz : ∀ i j, D.e i = 0 → D.e j = 0 → D.W i j = 0)
    (p : D.Copies S) (j : Fin m) (a : Fin 2) :
    output p (L.E (.inr j)) a = (L.blocks.B *ᵥ L.X p a) j := by
  rw [output_sum, ← Equiv.sum_comp L.E, Fintype.sum_sum_type]
  have e (b : Fin m) : mat D (L.E (.inr j)) (L.E (.inr b)) = 0 := by
    simp [mat, hz _ _ (L.off j) (L.off b)]
  simp only [e, zero_mul, sum_const_zero, add_zero]
  rfl

variable [CharP K 2]

lemma top (p : D.Copies S) (i : Fin n) (a : Fin 2) :
    output p (L.E (.inl i)) a =
    (L.blocks.G *ᵥ L.X p a) i + (L.blocks.Bᵀ *ᵥ L.U p a) i := by
  rw [output_sum, ← Equiv.sum_comp L.E, Fintype.sum_sum_type]
  have e (b : Fin m) : mat D (L.E (.inl i)) (L.E (.inr b)) =
      mat D (L.E (.inr b)) (L.E (.inl i)) := by
    have ne : ((L.E (.inl i)).2 : Fin k) ≠ (L.E (.inr b)).2 := by
      intro hh; have := L.on i; rw [hh, L.off] at this; exact zero_ne_one this
    have h := D.reciprocity (L.E (.inl i)).2 (L.E (.inr b)).2
    rw [L.off, mul_zero, ite_eq_right ne, zero_add, add_eq_zero_iff_eq_neg, CharTwo.neg_eq] at h
    unfold mat
    simp only [h, eq_comm]
  simp_rw [e]
  rfl

lemma good (hs : ∀ i, D.e i = 0 → D.s i = 0)
    (hz : ∀ i j, D.e i = 0 → D.e j = 0 → D.W i j = 0) (p : D.Copies S) :
    L.blocks.model.good (L.pack p) := by
  refine ⟨⟨L.total_zero p 0, L.total_zero p 1, fun j => ?_⟩, ?_, ?_⟩
  · change (L.blocks.B *ᵥ L.X p 0) j ≠ 0 ∨ (L.blocks.B *ᵥ L.X p 1) j ≠ 0
    rw [← L.bottom hz, ← L.bottom hz]
    by_contra! h
    apply (value_quad p _).2 (L.off j)
    ext a; fin_cases a
    · exact h.1
    · exact h.2
  · funext i
    exact L.blocks.front_zero i (L.X p 0) (L.X p 1) (L.U p 0) (L.U p 1)
      (value p (L.E (.inl i))) _ rfl rfl (L.top p i 0) (L.top p i 1) (value_quad p _).1
  · funext j
    exact L.blocks.back_zero j (L.X p 0) (L.X p 1) (L.U p 0) (L.U p 1)
      (value p (L.E (.inr j))) _ rfl rfl (L.bottom hz p j 0) (L.bottom hz p j 1)
      (hs _ (L.off j)) (value_quad p _).1

end Layout
end

theorem uniformFourier_proved : TwistCompatibility.Upstream.Frequency.UniformFourier := by
  intro K _ _ _ k D he hs hz S hS
  let P : Idx S → Prop := fun i => D.e i.2 ≠ 0
  let n := Fintype.card {i // P i}
  let m := Fintype.card {i // ¬P i}
  let E : Fin n ⊕ Fin m ≃ Idx S :=
    (Equiv.sumCongr (Fintype.equivFin _).symm (Fintype.equivFin _).symm).trans (Equiv.sumCompl P)
  have hn : 0 < n := by
    obtain ⟨i,hi,h⟩ := hS
    exact Fintype.card_pos_iff.mpr ⟨⟨(true,⟨i,hi⟩),h⟩⟩
  have hnm : n+m = 2*S.card := by simpa [Idx] using Fintype.card_congr E
  have on (i : Fin n) : D.e (E (.inl i)).2 = 1 := by
    have h : P (E (.inl i)) := ((Fintype.equivFin {i // P i}).symm i).property
    exact mul_left_cancel₀ h (by rw [mul_one, ← sq, he])
  have off (j : Fin m) : D.e (E (.inr j)).2 = 0 := by
    have h : ¬P (E (.inr j)) := ((Fintype.equivFin {i // ¬P i}).symm j).property
    exact not_ne_iff.mp h
  let L : Layout D S n m := ⟨E,on,off⟩
  refine ⟨n,m,hn,hnm,L.blocks.model.toPencil,?_⟩
  rw [← hnm]
  refine le_trans (Nat.mul_le_mul_right _ ?_) (L.blocks.model.estimate hn)
  exact Nat.card_le_card_of_injective
    (fun p => (⟨L.pack p, L.good hs hz p⟩ : {z // L.blocks.model.good z}))
    fun _ _ h => L.injective (congrArg Subtype.val h)

end TwistCompatibility.Upstream.Frequency
