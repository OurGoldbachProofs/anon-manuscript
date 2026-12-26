import AlgebraicLifting.MultiResV8.CayleyKernel
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! The discriminant criterion, including inseparability of the binary slice quadratic in characteristic two. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.MultiResV8.Cayley
open Matrix
variable {R : Type} [CommRing R]

def gradient (T : Tensor R) : Mat R :=
  !![2*(T 0).det,pair (T 0) (T 1);pair (T 0) (T 1),2*(T 1).det]

theorem gradient_det (T : Tensor R) : (gradient T).det = -Det T := by
  simp [gradient,det_fin_two,Det]
  ring

theorem gradient_apply (T : Tensor R) (x : Vec R) (i : Fin 2) :
    (gradient T *ᵥ x) i = pair (pencil T x) (T i) := by
  fin_cases i <;> simp [gradient,Matrix.mulVec,dotProduct,Fin.sum_univ_two,
    pencil,pair_formula,det_fin_two] <;> ring

theorem euler (T : Tensor R) (x : Vec R) :
    x ⬝ᵥ (gradient T *ᵥ x) = 2 * (pencil T x).det := by
  simp [gradient,dotProduct,Matrix.mulVec,Fin.sum_univ_two,det_pencil]
  ring

variable {K : Type} [Field K]

theorem singular_gradient (T : Tensor K) : Singular T ↔
    ∃ x : Vec K, x ≠ 0 ∧ (pencil T x).det = 0 ∧ gradient T *ᵥ x = 0 := by
  rw [singular_double_root]
  simp only [DoubleRoot,funext_iff,Pi.zero_apply,gradient_apply]

theorem gradient_resultant_zero (T : Tensor K) :
    Det T = 0 ↔ ∃ x : Vec K, x ≠ 0 ∧ gradient T *ᵥ x = 0 := by
  rw [Matrix.exists_mulVec_eq_zero_iff,gradient_det,neg_eq_zero]

theorem singular_discriminant {T : Tensor K} (h : Singular T) : Det T = 0 := by
  obtain ⟨x,hx,_,hg⟩ := (singular_gradient T).mp h
  exact (gradient_resultant_zero T).mpr ⟨x,hx,hg⟩

theorem hyperdet_odd (T : Tensor K) (h : (2 : K) ≠ 0) : Det T = 0 ↔ Singular T := by
  refine ⟨fun he => ?_,singular_discriminant⟩
  obtain ⟨x,hx,hg⟩ := (gradient_resultant_zero T).mp he
  have H := euler T x
  rw [hg,dotProduct_zero] at H
  exact (singular_gradient T).mpr ⟨x,hx,(mul_eq_zero.mp H.symm).resolve_left h,hg⟩

theorem hyperdet_even (T : Tensor K) (h : (2 : K) = 0) :
    Singular T ↔ Det T = 0 ∧ ∃ x : Vec K, x ≠ 0 ∧ (pencil T x).det = 0 := by
  constructor
  · intro hs
    obtain ⟨x,hx,hd,_⟩ := (singular_gradient T).mp hs
    exact ⟨singular_discriminant hs,x,hx,hd⟩
  rintro ⟨he,x,hx,hd⟩
  have h₄ : (4 : K) = 0 := by rw [show (4 : K) = 2*2 by norm_num,h,zero_mul]
  rw [Det,h₄,zero_mul,zero_mul,sub_zero,sq_eq_zero_iff] at he
  apply (singular_gradient T).mpr
  refine ⟨x,hx,hd,?_⟩
  funext i
  fin_cases i <;> simp [gradient,Matrix.mulVec,dotProduct,Fin.sum_univ_two,h,he]

theorem hyperdet_even_squares (T : Tensor K) (h : (2 : K) = 0)
    (hs : ∀ b : K, ∃ t : K, t ^ 2 = b) : Det T = 0 ↔ Singular T := by
  rw [hyperdet_even T h]
  refine ⟨fun he => ⟨he,?_⟩,And.left⟩
  have h₄ : (4 : K) = 0 := by rw [show (4 : K) = 2*2 by norm_num,h,zero_mul]
  rw [Det,h₄,zero_mul,zero_mul,sub_zero,sq_eq_zero_iff] at he
  by_cases ha : (T 0).det = 0
  · exact ⟨![1,0],by intro e; simpa using congrFun e 0,by simp [det_pencil,ha]⟩
  obtain ⟨t,ht⟩ := hs (-(T 1).det / (T 0).det)
  refine ⟨![t,1],by intro e; simpa using congrFun e 1,?_⟩
  simp [det_pencil,he,ht,mul_div_cancel₀ _ ha]

theorem hyperdet_222 [IsAlgClosed K] (T : Tensor K) :
    Det T = 0 ↔ ∃ x y z : Vec K, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧
      MvPolynomial.eval (coordinates x y z) (equation T) = 0 ∧
      ∀ i, MvPolynomial.eval (coordinates x y z) (MvPolynomial.pderiv i (equation T)) = 0 := by
  rw [← singular_iff]
  by_cases h : (2 : K) = 0
  · exact hyperdet_even_squares T h (fun b => IsAlgClosed.exists_pow_nat_eq b (by decide))
  exact hyperdet_odd T h

end AlgebraicLifting.MultiResV8.Cayley
