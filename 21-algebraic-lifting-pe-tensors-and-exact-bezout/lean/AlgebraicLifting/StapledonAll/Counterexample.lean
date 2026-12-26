import AlgebraicLifting.StapledonAll.Simplex

/-! The first coefficient of the second summand need not be its minimum.
The example is a lattice simplex of dimension five and codegree three. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.StapledonAll
open Ehrhart HStar HStarV7 MixedVolume Finset Polynomial
open scoped Pointwise Classical

namespace Example

theorem coefficients (i : ℕ) :
    (hStar P).coeff i = (if i = 0 then 1 else 0) + 2*(if i = 1 then 1 else 0) +
      (if i = 2 then 1 else 0) + 2*(if i = 3 then 1 else 0) := by
  simp only [numerator,coeff_add,Polynomial.coeff_one,coeff_C_mul,Polynomial.coeff_X,
    coeff_X_pow,eq_comm]

theorem degree : (hStar P).natDegree = 3 := by
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coefficients,ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),ite_eq_right (by omega)]
    norm_num
  exact le_natDegree_of_ne_zero (by norm_num [coefficients])

theorem period (i : ℕ) : (uniform 3*hStar P).coeff i =
    (hStar P).coeff i + (if 1 ≤ i then (hStar P).coeff (i-1) else 0) +
      (if 2 ≤ i then (hStar P).coeff (i-2) else 0) := by
  rw [uniform,show 3 = 2+1 from rfl,sum_range_succ,sum_range_succ,sum_range_one,
    pow_zero,add_mul,add_mul,one_mul,coeff_add,coeff_add,coeff_X_pow_mul',coeff_X_pow_mul']

theorem forced {a b : ℝ[X]} (he : uniform 3 * hStar P = a + X^3 * b)
    (ha : Palindrome a 5) :
    b.coeff 0 = 1 ∧ b.coeff 1 = 0 ∧ b.coeff 2 = 1 := by
  have e (i : ℕ) := period i
  simp only [he,coeff_add,coeff_X_pow_mul'] at e
  have e₀ := e 0
  have e₁ := e 1
  have e₂ := e 2
  have e₃ := e 3
  have e₄ := e 4
  have e₅ := e 5
  norm_num [coefficients] at e₀ e₁ e₂ e₃ e₄ e₅
  have h₀ : a.coeff 0 = a.coeff 5 := ha.2 0 (by decide)
  have h₁ : a.coeff 1 = a.coeff 4 := ha.2 1 (by decide)
  have h₂ : a.coeff 2 = a.coeff 3 := ha.2 2 (by decide)
  exact ⟨by linarith,by linarith,by linarith⟩

end Example

theorem minimum_counterexample :
    ∃ Q : Set (Fin 5 → ℝ), IntegralHull Q ∧ (interior Q).Nonempty ∧ dim Q = 5 ∧
      count (intrinsicInterior ℝ Q) 1 = 0 ∧ (hStar Q).natDegree = 3 ∧
      dim Q + 1 - (hStar Q).natDegree = 3 ∧
      hStar Q = 1 + C 2*X + X^2 + C 2*X^3 ∧
      (∀ a b : ℝ[X], uniform 3 * hStar Q = a + X^3*b → Palindrome a 5 →
        b.coeff 0 = 1 ∧ b.coeff 1 = 0 ∧ b.coeff 2 = 1) ∧
      ¬ ∃ a b : ℝ[X], uniform 3 * hStar Q = a + X^3*b ∧ Palindrome a 5 ∧
        b.coeff 0 ≤ b.coeff 1 := by
  refine ⟨Example.P,Example.hull,Example.frame.simplex_full,Example.full,?_,Example.degree,
    by rw [Example.degree,Example.full],Example.numerator,fun _ _ => Example.forced,?_⟩
  · have h := HStar.coeff_top Example.hull (Example.frame.simplex_full.mono interior_subset)
    rw [coeff_eq_zero_of_natDegree_lt (by rw [Example.degree,Example.full]; decide)] at h
    exact_mod_cast h.symm
  rintro ⟨a,b,he,ha,hb⟩
  obtain ⟨h₀,h₁,_⟩ := Example.forced he ha
  linarith

end AlgebraicLifting.StapledonAll
