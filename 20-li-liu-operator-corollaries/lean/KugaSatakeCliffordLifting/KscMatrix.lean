import KugaSatakeCliffordLifting.KscClassification

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace KugaSatakeCliffordLifting

open scoped TensorProduct
open Matrix
variable {K A B : Type*} [Field K] [Ring A] [Algebra K A] [Ring B] [Algebra K B]

theorem azFaithful [ha : IsAzumaya K A] [Nontrivial B] (f : A →ₐ[K] B) :
    Function.Injective f := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra ne
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one K ne
  have kill (t : A ⊗[K] Aᵐᵒᵖ) : f (AlgHom.mulLeftRight K A t x) = 0 := by
    induction t using TensorProduct.inductionOn with
    | tmul u v => rw [AlgHom.mulLeftRight_apply, map_mul, map_mul, hx, mul_zero, zero_mul]
    | add u v hu hv => rw [map_add,LinearMap.add_apply,map_add,hu,hv,add_zero]
  obtain ⟨t,ht⟩ := ha.bij.2 (l.smulRight (1:A))
  have bad := kill t
  rw [ht, LinearMap.smulRight_apply, hl, one_smul, map_one] at bad
  exact one_ne_zero bad

abbrev MatTwo (K : Type*) := Matrix (Fin 2) (Fin 2) K

variable {a b : K}

def normMatrix (s t : K) (e : s*s-a*t*t=b) :
    QuaternionAlgebra.Basis (MatTwo K) a 0 b where
  i := !![0,a;1,0]
  j := !![s,-a*t;t,-s]
  k := !![0,a;1,0] * !![s,-a*t;t,-s]
  i_mul_i := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]
  j_mul_j := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ, ← e]
      <;> ring
  i_mul_j := rfl
  j_mul_i := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

def squareMatrix (b s : K) (e : s*s=a) : QuaternionAlgebra.Basis (MatTwo K) a 0 b where
  i := !![s,0;0,-s]
  j := !![0,b;1,0]
  k := !![s,0;0,-s] * !![0,b;1,0]
  i_mul_i := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ, e]
  j_mul_j := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]
  i_mul_j := rfl
  j_mul_i := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]
    ring

def isotropicMatrices (x y z : K) (v : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (e : x*x - a*y*y - b*z*z = 0) : QuaternionAlgebra.Basis (MatTwo K) a 0 b := by
  classical
  by_cases hz : z = 0
  · have hy : y ≠ 0 := by
      intro h
      rw [hz,h,mul_zero,mul_zero,sub_zero,sub_zero,mul_self_eq_zero] at e
      exact v.elim (fun he => he e) (fun hs => hs.elim (fun he => he h) (fun he => he hz))
    apply squareMatrix b (x/y)
    rw [hz] at e
    field_simp
    linear_combination e
  · apply normMatrix (x/z) (y/z)
    field_simp
    linear_combination e

variable [CharZero K]

def quaternionMatrix (ha : a ≠ 0) (hb : b ≠ 0) (p : QuaternionAlgebra.Basis (MatTwo K) a 0 b) :
    Quat a b ≃ₐ[K] MatTwo K := by
  let := quatAz ha hb
  have hi := azFaithful p.liftHom
  have e : Module.finrank K (Quat a b) = Module.finrank K (MatTwo K) := by
    rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self]
    exact QuaternionAlgebra.finrank_eq_four _ _ _
  exact AlgEquiv.ofBijective p.liftHom ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank e (f := p.liftHom.toLinearMap)).mp hi⟩

variable {V : Type*} [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}

def splitTernary (D : Orthogonal Q 2) (x y z : K) (v : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (h : Q (D.b 0)*x*x + Q (D.b 1)*y*y + Q (D.b 2)*z*z = 0) :
    CliffordAlgebra.even Q ≃ₐ[K] MatTwo K := by
  refine (ternary D).symm.trans (quaternionMatrix ((frame D).nz _) ((frame D).nz _)
    (isotropicMatrices (Q (D.b 0)*x) y z ?_ ?_))
  · exact v.imp_left (mul_ne_zero (D.regular 0))
  · change _ - (-(Q (D.b 0)*Q (D.b 1)))*y*y - (-(Q (D.b 0)*Q (D.b 2)))*z*z = 0
    linear_combination Q (D.b 0) * h

end KugaSatakeCliffordLifting
