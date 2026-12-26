import AlgebraicLifting.ProjectiveEq.BlockFace

/-! Multiplicativity of a facial evaluation at the prescribed polytope bound. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.ProjectiveEq

open MvPolynomial MixedVolume Intersection Finset

variable {γ β K : Type} [Fintype γ] [Fintype β] [DecidableEq β] [Field K]
  {t : γ → β} {w : γ → ℤ} {b : β → ℤ}
  {d e : β → ℕ} {p q : MvPolynomial γ K} {x : γ → K} {a z : K}

def FaceValue (t : γ → β) (w : γ → ℤ) (b : β → ℤ) (x : γ → K)
    (d : β → ℕ) (p : MvPolynomial γ K) (a : K) : Prop :=
  p ∈ MixedVolume.slice K (blockPoly t d) ∧
    eval x (weightedHomogeneousComponent (faceWeight w) (-floorHeight b d) p) = a

theorem FaceValue.eval_initial (h : Minima t w b) {P : MixedVolume.Poly γ}
    (hP : P.body = blockPoly t d) (hp : FaceValue t w b x d p a) :
    eval x (initialForm P w p) = a := by
  rw [h.initial hP hp.1,hp.2]

theorem FaceValue.sum {α : Type} (s : Finset α)
    (f : α → MvPolynomial γ K) (g : α → K)
    (hf : ∀ i ∈ s, FaceValue t w b x d (f i) (g i)) :
    FaceValue t w b x d (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  refine ⟨Submodule.sum_mem _ (fun i hi => (hf i hi).1), ?_⟩
  rw [map_sum,map_sum]
  exact sum_congr rfl fun i hi => (hf i hi).2

theorem FaceValue.add (hp : FaceValue t w b x d p a) (hq : FaceValue t w b x d q z) :
    FaceValue t w b x d (p+q) (a+z) :=
  ⟨Submodule.add_mem _ hp.1 hq.1,by rw [map_add,map_add,hp.2,hq.2]⟩

theorem FaceValue.sub (hp : FaceValue t w b x d p a) (hq : FaceValue t w b x d q z) :
    FaceValue t w b x d (p-q) (a-z) :=
  ⟨Submodule.sub_mem _ hp.1 hq.1,by rw [map_sub,map_sub,hp.2,hq.2]⟩

theorem FaceValue.mul (h : Minima t w b) (hp : FaceValue t w b x d p a)
    (hq : FaceValue t w b x e q z) : FaceValue t w b x (d+e) (p*q) (a*z) := by
  refine ⟨by rw [← blockPoly_add]; exact mul_slice hp.1 hq.1, ?_⟩
  have he : -floorHeight b (d+e) = -floorHeight b d + -floorHeight b e := by
    simp [floorHeight,mul_add,sum_add_distrib,add_comm]
  let v := faceWeight w
  let A := -floorHeight b d
  let B := -floorHeight b e
  have hm : weightedHomogeneousComponent v (A+B) (p*q) =
      weightedHomogeneousComponent v A p * weightedHomogeneousComponent v B q := by
    classical
    ext u
    rw [coeff_weightedHomogeneousComponent]
    split
    next hu => exact top_component_mul v p q (h.bound hp.1) (h.bound hq.1) u hu
    next hu =>
      symm
      by_contra hz
      exact hu (((weightedHomogeneousComponent_isWeightedHomogeneous (w := v) A p).mul
        (weightedHomogeneousComponent_isWeightedHomogeneous (w := v) B q)) hz)
  rw [he,hm,map_mul,hp.2,hq.2]

theorem constant_face (c : K) :
    FaceValue t w b x d (C c) (if floorHeight b d = 0 then c else 0) := by
  classical
  constructor
  · apply MixedVolume.mem_slice.mpr
    intro m hm
    change m ∈ (monomial 0 c : MvPolynomial γ K).support at hm
    have hm' : m = 0 := mem_singleton.mp (support_monomial_subset hm)
    rw [hm',show embed ((0 : γ →₀ ℕ) : γ → ℕ) = 0 by ext; simp [embed]]
    exact zero_mem_blockPoly _ _
  by_cases he : floorHeight b d = 0
  · rw [ite_eq_left he,he,neg_zero,
      (isWeightedHomogeneous_C _ _).weightedHomogeneousComponent_same,eval_C]
  rw [ite_eq_right he,(isWeightedHomogeneous_C _ _).weightedHomogeneousComponent_ne _
    (neg_ne_zero.mpr he),map_zero]

theorem scalar_face (c : K) : FaceValue t w b x 0 (C c) c := by
  simpa only [floorHeight,Pi.zero_apply,Nat.cast_zero,mul_zero,sum_const_zero,ite_true] using
    (constant_face (t := t) (w := w) (b := b) (x := x) (d := 0) c)

theorem FaceValue.pow (h : Minima t w b) (hp : FaceValue t w b x d p a)
    (n : ℕ) : FaceValue t w b x (n • d) (p ^ n) (a ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero,zero_smul]
    simpa only [map_one] using scalar_face (t := t) (w := w) (b := b) (x := x) 1
  | succ n ih =>
    rw [succ_nsmul,pow_succ,pow_succ]
    exact FaceValue.mul h ih hp

theorem FaceValue.prod (h : Minima t w b) {α : Type} (s : Finset α)
    (D : α → β → ℕ) (f : α → MvPolynomial γ K) (g : α → K)
    (hf : ∀ i, FaceValue t w b x (D i) (f i) (g i)) :
    FaceValue t w b x (∑ i ∈ s, D i) (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty,prod_empty,prod_empty]
    simpa only [map_one] using scalar_face (t := t) (w := w) (b := b) (x := x) 1
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi,prod_insert hi]
    exact FaceValue.mul h (hf i) ih

theorem variable_face (i : γ) :
    FaceValue t w b x (Pi.single (t i) 1) (X i) (if w i = b (t i) then x i else 0) := by
  classical
  constructor
  · apply MixedVolume.mem_slice.mpr
    intro m hm
    change m ∈ (monomial (Finsupp.single i 1) 1 : MvPolynomial γ K).support at hm
    have hm' : m = Finsupp.single i 1 := mem_singleton.mp (support_monomial_subset hm)
    rw [hm',Finsupp.single_eq_pi_single]
    exact blockSingle_vertex t i 1
  rw [floorHeight_single,Nat.cast_one,mul_one]
  by_cases he : w i = b (t i)
  · rw [ite_eq_left he,← he,show -(w i : ℝ) = faceWeight w i from rfl,
      (isWeightedHomogeneous_X K _ _).weightedHomogeneousComponent_same,eval_X]
  have hn : -(b (t i) : ℝ) ≠ faceWeight w i := by
    simp [faceWeight,Ne.symm he]
  rw [ite_eq_right he,(isWeightedHomogeneous_X K _ _).weightedHomogeneousComponent_ne _ hn,map_zero]

end AlgebraicLifting.ProjectiveEq
