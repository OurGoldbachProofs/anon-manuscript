import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CentralSimpleAlgebrasAndCubics
namespace Central

/-!
A minimal-support argument for simplicity of a tensor product. The coefficient algebra
on the left is central. The second factor need only be simple.
-/

open TensorProduct Module MulOpposite

section
variable {F A B ι : Type*} [Field F] [Ring A] [Ring B] [Algebra F A] [Algebra F B]
  [DecidableEq ι] (b : Basis ι F B)

lemma coord_left (a : A) (x : A ⊗[F] B) (j : ι) :
    equivFinsuppOfBasisRight b (a ⊗ₜ[F] (1 : B) * x) j =
    a * equivFinsuppOfBasisRight b x j := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [mul_add, map_add, Finsupp.add_apply, hx, hy]
  | tmul x y => simp

lemma coord_right (a : A) (x : A ⊗[F] B) (j : ι) :
    equivFinsuppOfBasisRight b (x * a ⊗ₜ[F] (1 : B)) j =
    equivFinsuppOfBasisRight b x j * a := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [add_mul, map_add, Finsupp.add_apply, hx, hy]
  | tmul x y => simp

/-- The possible leading coefficients in an ideal with prescribed zero coordinates. -/
noncomputable def coefficients (I : TwoSidedIdeal (A ⊗[F] B)) (s : Finset ι) (i : ι) : TwoSidedIdeal A :=
  let e := equivFinsuppOfBasisRight (M := A) b
  TwoSidedIdeal.mk' {a | ∃ x ∈ I, (∀ j ∉ s, e x j = 0) ∧ e x i = a}
    ⟨0, I.zero_mem, by simp⟩
    (by
      rintro _ _ ⟨x, hx, h, rfl⟩ ⟨y, hy, g, rfl⟩
      refine ⟨x+y, I.add_mem hx hy, fun j hj => ?_, by simp⟩
      simp [h j hj, g j hj])
    (by
      rintro _ ⟨x, hx, h, rfl⟩
      refine ⟨-x, I.neg_mem hx, fun j hj => ?_, by simp⟩
      simp [h j hj])
    (by
      rintro a _ ⟨x, hx, h, rfl⟩
      refine ⟨a ⊗ₜ[F] (1 : B) * x, I.mul_mem_left _ _ hx, fun j hj => ?_, coord_left b a x i⟩
      rw [show e _ j = _ from coord_left b a x j, h j hj, mul_zero])
    (by
      rintro _ a ⟨x, hx, h, rfl⟩
      refine ⟨x * a ⊗ₜ[F] (1 : B), I.mul_mem_right _ _ hx, fun j hj => ?_, coord_right b a x i⟩
      rw [show e _ j = _ from coord_right b a x j, h j hj, zero_mul])

lemma right_of_central [Algebra.IsCentral F A] (x : A ⊗[F] B)
    (h : ∀ a : A, a ⊗ₜ[F] (1 : B) * x = x * a ⊗ₜ[F] (1 : B)) (c : Basis ι F B) :
    ∃ y : B, x = (1 : A) ⊗ₜ[F] y := by
  let e := equivFinsuppOfBasisRight (M := A) c
  have hc (j : ι) : ∃ r : F, e x j = algebraMap F A r := by
    refine (Algebra.IsCentral.mem_center_iff F).mp (Subalgebra.mem_center_iff.mpr ?_)
    intro a
    exact (coord_left c a x j).symm.trans
      ((congrArg (fun z => e z j) (h a)).trans (coord_right c a x j))
  choose r hr using hc
  refine ⟨∑ j ∈ (e x).support, (r j) • c j, ?_⟩
  have hrx := e.symm_apply_apply x
  change (equivFinsuppOfBasisRight c).symm (e x) = x at hrx
  rw [equivFinsuppOfBasisRight_symm_apply, Finsupp.sum] at hrx
  refine hrx.symm.trans ?_
  rw [tmul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hr, Algebra.algebraMap_eq_smul_one, smul_tmul]

lemma central_in_ideal [IsSimpleRing A] (I : TwoSidedIdeal (A ⊗[F] B))
    (hI : I ≠ ⊥) (c : Basis ι F B) :
    ∃ x ∈ I, x ≠ 0 ∧ ∀ a : A, a ⊗ₜ[F] (1 : B) * x = x * a ⊗ₜ[F] (1 : B) := by
  let e := equivFinsuppOfBasisRight (M := A) c
  obtain ⟨x, hx, hx0⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hI)
  obtain ⟨z, ⟨hz, hz0⟩, hmin⟩ :=
    (measure (fun x => (e x).support.card)).wf.has_min {x | x ∈ I ∧ x ≠ 0} ⟨x, hx, hx0⟩
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr (show e z ≠ 0 by simpa using hz0)
  have h1 := IsSimpleRing.one_mem_of_ne_zero_mem (coefficients c I (e z).support i)
    (Finsupp.mem_support_iff.mp hi) (by
      rw [coefficients, TwoSidedIdeal.mem_mk']
      exact ⟨z, hz, fun j hj => Finsupp.notMem_support_iff.mp hj, rfl⟩)
  rw [coefficients, TwoSidedIdeal.mem_mk'] at h1
  obtain ⟨y, hy, hy0, hyi⟩ : ∃ y ∈ I, (∀ j ∉ (e z).support, e y j = 0) ∧ e y i = 1 := h1
  refine ⟨y, hy, ?_, fun a => ?_⟩
  · rintro rfl
    simp at hyi
  apply sub_eq_zero.mp
  by_contra h
  let w := a ⊗ₜ[F] (1 : B) * y - y * a ⊗ₜ[F] (1 : B)
  have hw (j : ι) : e w j = a * e y j - e y j * a := by
    simp only [e, w, map_sub, Finsupp.sub_apply, coord_left, coord_right]
  apply hmin w ⟨I.sub_mem (I.mul_mem_left _ _ hy) (I.mul_mem_right _ _ hy), h⟩
  apply Finset.card_lt_card
  constructor
  · intro j hj
    by_contra hzj
    exact Finsupp.mem_support_iff.mp hj (by rw [hw, hy0 j hzj, mul_zero, zero_mul, sub_self])
  · intro hsub
    exact Finsupp.mem_support_iff.mp (hsub hi) (by rw [hw, hyi, mul_one, one_mul, sub_self])

end

theorem simpleTensor (F A B : Type*) [Field F] [Ring A] [Ring B] [Algebra F A] [Algebra F B]
    [IsSimpleRing A] [IsSimpleRing B] [Algebra.IsCentral F A] : IsSimpleRing (A ⊗[F] B) := by
  classical
  apply IsSimpleRing.of_eq_bot_or_eq_top
  intro I
  rw [or_iff_not_imp_left, ← I.one_mem_iff]
  intro hI
  let c := Module.Free.chooseBasis F B
  obtain ⟨x, hx, hx0, hc⟩ := central_in_ideal I hI c
  obtain ⟨y, rfl⟩ := right_of_central x hc c
  have hy : y ≠ 0 := fun h => hx0 (by rw [h, tmul_zero])
  let f : B →ₐ[F] A ⊗[F] B := Algebra.TensorProduct.includeRight
  have h1 := IsSimpleRing.one_mem_of_ne_zero_mem (TwoSidedIdeal.comap f I) hy
    ((TwoSidedIdeal.mem_comap f).mpr hx)
  simpa using (TwoSidedIdeal.mem_comap f).mp h1

/-- The enveloping algebra acts on the underlying vector space by left and right products. -/
noncomputable def tensorEnd (F A : Type*) [Field F] [Ring A] [Algebra F A]
    [FiniteDimensional F A] [IsSimpleRing A] [Algebra.IsCentral F A] :
    A ⊗[F] Aᵐᵒᵖ ≃ₐ[F] Module.End F A := by
  letI := simpleTensor F A Aᵐᵒᵖ
  let f := AlgHom.mulLeftRight F A
  have hi : Function.Injective f := RingHom.injective f.toRingHom
  refine AlgEquiv.ofBijective f ⟨hi, ?_⟩
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := f.toLinearMap) ?_).mp hi
  change finrank F (A ⊗[F] Aᵐᵒᵖ) = finrank F (A →ₗ[F] A)
  rw [finrank_tensorProduct, finrank_linearMap, ← (opLinearEquiv F (M := A)).finrank_eq]

end Central
end CentralSimpleAlgebrasAndCubics
