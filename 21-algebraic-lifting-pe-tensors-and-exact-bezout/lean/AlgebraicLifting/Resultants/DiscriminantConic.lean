import AlgebraicLifting.Resultants.DiscriminantCriterion

/-! # Integral scalar discriminant of a ternary quadratic -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Resultants

open MvPolynomial

open Matrix

/-- Coefficients of a conic in the order x², y², z², yz, zx, xy. -/
structure ConicCoefficients (K : Type) where
  a : K
  b : K
  c : K
  d : K
  e : K
  f : K

namespace ConicCoefficients
variable {K : Type} [Field K] (q : ConicCoefficients K)

def equation : Form K :=
  C q.a * X 0 ^ 2 + C q.b * X 1 ^ 2 + C q.c * X 2 ^ 2 +
  C q.d * (X 1 * X 2) + C q.e * (X 2 * X 0) + C q.f * (X 0 * X 1)

def polar : Matrix (Fin 3) (Fin 3) K :=
  !![2*q.a, q.f, q.e; q.f, 2*q.b, q.d; q.e, q.d, 2*q.c]

/-- This integral polynomial remains meaningful in characteristic two. -/
def discriminant : K :=
  4*q.a*q.b*q.c + q.d*q.e*q.f - q.a*q.d^2 - q.b*q.e^2 - q.c*q.f^2

theorem homogeneous : q.equation.IsHomogeneous 2 := by
  have h (a : K) (j : Fin 3) : (C a * X j ^ 2).IsHomogeneous 2 :=
    (isHomogeneous_X_pow _ _).C_mul _
  have g (a : K) (i j : Fin 3) : (C a * (X i * X j)).IsHomogeneous 2 :=
    ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).C_mul _
  exact (((((h q.a 0).add (h q.b 1)).add (h q.c 2)).add (g q.d 1 2)).add
    (g q.e 2 0)).add (g q.f 0 1)

theorem polar_det : q.polar.det = 2 * q.discriminant := by
  simp [polar,Matrix.det_fin_three,discriminant]
  ring

theorem gradient_eval (x : Fin 3 → K) (i : Fin 3) :
    eval x (pderiv i q.equation) = (q.polar *ᵥ x) i := by
  fin_cases i <;> simp [equation,polar,pderiv_X,Matrix.mulVec,dotProduct,
    Fin.sum_univ_three] <;> ring

theorem singular_iff_kernel :
    HasSingularPoint q.equation ↔
      ∃ x : Fin 3 → K, x ≠ 0 ∧ eval x q.equation = 0 ∧ q.polar *ᵥ x = 0 := by
  simp only [HasSingularPoint,gradient_eval,funext_iff,Pi.zero_apply]

theorem discriminant_odd (hn : (2 : K) ≠ 0) :
    q.discriminant = 0 ↔ HasSingularPoint q.equation := by
  rw [← mul_eq_zero_iff_left hn, ← q.polar_det, ← Matrix.exists_mulVec_eq_zero_iff,
    q.singular_iff_kernel]
  constructor
  · rintro ⟨x,hx,h⟩
    refine ⟨x,hx,?_,h⟩
    have he := congrArg (eval x) q.homogeneous.sum_X_mul_pderiv
    simp only [map_sum, map_mul, gradient_eval, h, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, nsmul_eq_mul, map_ofNat, Nat.cast_ofNat] at he
    exact (mul_eq_zero.mp he.symm).resolve_left hn
  rintro ⟨x,hx,_,h⟩
  exact ⟨x,hx,h⟩

def radicalVector : Fin 3 → K := ![q.d, q.e, q.f]

section Even
variable [CharP K 2]

theorem radical_kernel : q.polar *ᵥ q.radicalVector = 0 := by
  funext i
  fin_cases i <;> simp [polar,radicalVector,Matrix.mulVec,dotProduct,Fin.sum_univ_three,
    CharTwo.two_eq_zero,CharTwo.add_eq_zero,mul_comm]

theorem radical_eval : eval q.radicalVector q.equation = q.discriminant := by
  calc
    _ = q.discriminant + 2*(q.a*q.d^2 + q.b*q.e^2 + q.c*q.f^2 +
        q.d*q.e*q.f - 2*q.a*q.b*q.c) := by
      simp [radicalVector,equation,discriminant]
      ring
    _ = _ := by rw [CharTwo.two_eq_zero,zero_mul,add_zero]

theorem kernel_proportional {x : Fin 3 → K} (h : q.polar *ᵥ x = 0) (i : Fin 3) :
    x i • q.radicalVector = q.radicalVector i • x := by
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  have h₂ := congrFun h 2
  simp [polar, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    CharTwo.two_eq_zero,CharTwo.add_eq_zero] at h₀ h₁ h₂
  funext j
  fin_cases i <;> fin_cases j <;>
    simp [radicalVector, mul_comm, h₀, h₁, h₂]

theorem singular_discriminant (h : HasSingularPoint q.equation) : q.discriminant = 0 := by
  obtain ⟨x,hx,he,hk⟩ := q.singular_iff_kernel.mp h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  have hu := congrArg (fun y => eval y q.equation) (q.kernel_proportional hk i)
  simp only [q.homogeneous.eval_smul, he, q.radical_eval, mul_zero] at hu
  exact (mul_eq_zero.mp hu).resolve_left (pow_ne_zero _ hi)

theorem diagonal_singular [IsAlgClosed K] (h : q.radicalVector = 0) :
    HasSingularPoint q.equation := by
  have hd := congrFun h 0
  have he := congrFun h 1
  have hf := congrFun h 2
  simp [radicalVector] at hd he hf
  have hz (x : Fin 3 → K) : q.polar *ᵥ x = 0 := by
    simp [polar,CharTwo.two_eq_zero,hd,he,hf,dotProduct,Fin.sum_univ_three]
  apply q.singular_iff_kernel.mpr
  by_cases ha : q.a = 0
  · refine ⟨![1,0,0],fun hx => ?_,?_,hz _⟩
    · have := congrFun hx 0
      simp at this
    simp [equation,ha]
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (-q.b / q.a) (n := 2) (by decide)
  refine ⟨![t,1,0],fun hx => ?_,?_,hz _⟩
  · have := congrFun hx 1
    simp at this
  simp [equation,ht,hf]
  rw [mul_comm,div_mul_cancel₀ _ ha,neg_add_cancel]

theorem discriminant_even [IsAlgClosed K] :
    q.discriminant = 0 ↔ HasSingularPoint q.equation := by
  refine ⟨fun h => ?_,q.singular_discriminant⟩
  by_cases hv : q.radicalVector = 0
  · exact q.diagonal_singular hv
  exact q.singular_iff_kernel.mpr ⟨_,hv,q.radical_eval.trans h,q.radical_kernel⟩

end Even

theorem discriminant_iff [IsAlgClosed K] :
    q.discriminant = 0 ↔ HasSingularPoint q.equation := by
  by_cases h : (2 : K) = 0
  · have _ : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa using h)
    exact q.discriminant_even
  exact q.discriminant_odd h

theorem discriminant_iff_resultant [IsAlgClosed K] :
    q.discriminant = 0 ↔ singularityResultant 2 (by decide) q.equation = 0 := by
  rw [q.discriminant_iff,discriminant_criterion _ q.homogeneous]

end ConicCoefficients

end AlgebraicLifting.Resultants
