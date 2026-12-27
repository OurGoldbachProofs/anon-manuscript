import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace KugaSatakeCliffordLifting

open scoped TensorProduct
open MulOpposite

variable {K A B : Type*} [Field K] [Ring A] [Ring B] [Algebra K A] [Algebra K B]

theorem azCriterion [Nontrivial A] [FiniteDimensional K A]
    (hs : Function.Surjective (AlgHom.mulLeftRight K A)) : IsAzumaya K A where
  bij := by
    have h : Module.finrank K (A ⊗[K] Aᵐᵒᵖ) = Module.finrank K (Module.End K A) := by
      rw [Module.finrank_tensorProduct, ← (opLinearEquiv K (M := A)).finrank_eq,
        Module.finrank_linearMap K K A A]
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank h
      (f := (AlgHom.mulLeftRight K A).toLinearMap)).mpr hs,hs⟩

theorem tensorAz [Nontrivial A] [Nontrivial B] [ha : IsAzumaya K A] [hb : IsAzumaya K B] :
    IsAzumaya K (A ⊗[K] B) := by
  apply azCriterion
  intro f
  obtain ⟨t,rfl⟩ := (homTensorHomEquiv K A B A B).surjective f
  change homTensorHomEquiv K A B A B t ∈ (AlgHom.mulLeftRight K (A ⊗[K] B)).range
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | tmul u v =>
    rw [homTensorHomEquiv_apply, TensorProduct.homTensorHomMap_apply]
    obtain ⟨p,rfl⟩ := ha.bij.2 u
    obtain ⟨q,rfl⟩ := hb.bij.2 v
    induction p using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, TensorProduct.map_add_left]; exact add_mem hx hy
    | tmul a b =>
      induction q using TensorProduct.inductionOn with
      | add x y hx hy => rw [map_add, TensorProduct.map_add_right]; exact add_mem hx hy
      | tmul c d =>
        refine ⟨(a ⊗ₜ[K] c) ⊗ₜ[K] op (b.unop ⊗ₜ[K] d.unop), ?_⟩
        apply TensorProduct.ext'
        intro x y
        change AlgHom.mulLeftRight K (A ⊗[K] B) _ (x ⊗ₜ[K] y) = _
        simp only [AlgHom.mulLeftRight_apply, TensorProduct.map_tmul, unop_op,
          Algebra.TensorProduct.tmul_mul_tmul]

abbrev Quat (a b : K) := QuaternionAlgebra K a 0 b

def sandwich (a b : A) : Module.End K A := AlgHom.mulLeftRight K A (a ⊗ₜ[K] op b)

theorem sandwich_mem (a b : A) : sandwich (K := K) a b ∈ (AlgHom.mulLeftRight K A).range :=
  ⟨_,rfl⟩

theorem sandwich_apply (a b x : A) : sandwich (K := K) a b x = a * x * b :=
  AlgHom.mulLeftRight_apply K A a (op b) x

variable {a b : K}
def qi (a b : K) : Quat a b := ⟨0,1,0,0⟩
def qj (a b : K) : Quat a b := ⟨0,0,1,0⟩
def qk (a b : K) : Quat a b := ⟨0,0,0,1⟩

def scalarPart (a b : K) : Module.End K (Quat a b) :=
  (4 : K)⁻¹ • (1 + a⁻¹ • sandwich (qi a b) (qi a b) +
    b⁻¹ • sandwich (qj a b) (qj a b) - (a*b)⁻¹ • sandwich (qk a b) (qk a b))

theorem scalar_mem (a b : K) :
    scalarPart a b ∈ (AlgHom.mulLeftRight K (Quat a b)).range := by
  let S := (AlgHom.mulLeftRight K (Quat a b)).range
  exact S.smul_mem (sub_mem (add_mem (add_mem S.one_mem
    (S.smul_mem (sandwich_mem _ _) _)) (S.smul_mem (sandwich_mem _ _) _))
    (S.smul_mem (sandwich_mem _ _) _)) _

variable [CharZero K]

theorem scalar_formula (ha : a ≠ 0) (hb : b ≠ 0) (x : Quat a b) :
    scalarPart a b x = x.re • (1 : Quat a b) := by
  ext <;> simp [scalarPart, sandwich_apply, qi, qj, qk, QuaternionAlgebra.re_mul,
    QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
    <;> field_simp <;> ring

theorem quatAz (ha : a ≠ 0) (hb : b ≠ 0) : IsAzumaya K (Quat a b) := by
  apply azCriterion
  intro f
  let S := (AlgHom.mulLeftRight K (Quat a b)).range
  let piece := fun u => sandwich (K := K) (f u) 1 * scalarPart a b * sandwich 1 u
  have mem (u : Quat a b) : piece u ∈ S :=
    mul_mem (mul_mem (sandwich_mem _ _) (scalar_mem a b)) (sandwich_mem _ _)
  change f ∈ S
  have e : f = piece 1 + a⁻¹ • piece (qi a b) + b⁻¹ • piece (qj a b) -
      (a*b)⁻¹ • piece (qk a b) := by
    apply LinearMap.ext
    intro x
    simp only [piece, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      mul_apply_eq_comp, sandwich_apply, one_mul, mul_one, scalar_formula ha hb, mul_smul_comm,
      ← map_smul, ← map_add, ← map_sub]
    congr 1
    ext <;> simp [qi, qj, qk, QuaternionAlgebra.re_mul] <;> field_simp
  rw [e]
  exact sub_mem (add_mem (add_mem (mem _) (S.smul_mem (mem _) _)) (S.smul_mem (mem _) _))
    (S.smul_mem (mem _) _)

end KugaSatakeCliffordLifting
