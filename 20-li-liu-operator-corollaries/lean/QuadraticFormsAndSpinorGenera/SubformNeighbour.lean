import QuadraticFormsAndSpinorGenera.SubformGeneric

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! A rank-three neighbour of a four-dimensional Pfister form. -/

namespace QuadraticFormsAndSpinorGenera
namespace Cassels

open Polynomial
open scoped nonZeroDivisors

theorem rational_squares_anis (n : ℕ) : Anis (1 : Fin n → ℚ) := by
  intro x hx
  simp only [diag,Pi.one_apply,one_mul] at hx
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x i))).mp hx
  funext i
  exact sq_eq_zero_iff.mp (h i (Finset.mem_univ _))

theorem neighbour {E : Type*} [Field E] (h : ¬ Anis (1 : Fin 4 → E)) :
    ¬ Anis (1 : Fin 3 → E) := by
  intro ha
  apply h
  intro x hx
  simp only [diag,Pi.one_apply,one_mul,Fin.sum_univ_four] at hx
  have hq : (x 0 * x 2 + x 1 * x 3)^2 + (x 0 * x 3 - x 1 * x 2)^2 +
      (x 2 ^2 + x 3 ^2)^2 = 0 := by
    linear_combination (x 2 ^2 + x 3 ^2) * hx
  have hzero (a b c : E) (he : a^2 + b^2 + c^2 = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
    have hh := ha ![a,b,c] (by simpa [diag, Fin.sum_univ_three] using he)
    exact ⟨congrFun hh 0, congrFun hh 1, congrFun hh 2⟩
  have hcd := (hzero _ _ _ hq).2.2
  obtain ⟨ha,hb,_⟩ := hzero (x 0) (x 1) 0 (by linear_combination hx - hcd)
  obtain ⟨hc,hd,_⟩ := hzero (x 2) (x 3) 0 (by simpa using hcd)
  funext i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd

theorem neighbour_counterexample :
    Anis (1 : Fin 3 → ℚ) ∧ Anis (1 : Fin 4 → ℚ) ∧
    Fintype.card (Fin 3) < Fintype.card (Fin 4) ∧
    ∃ (E : Type) (_ : Field E) (_ : NeZero (2 : E)) (_ : ℚ →+* E),
      ¬ Anis (1 : Fin 4 → E) ∧ ¬ Anis (1 : Fin 3 → E) ∧
      ¬ Hyperbolic (diag (1 : Fin 3 → E)) := by
  refine ⟨rational_squares_anis _, rational_squares_anis _, by decide, ?_⟩
  obtain ⟨E,inst,ht,e,h,q⟩ := generic_split _ _ (rational_squares_anis 3)
    (rational_squares_anis 4) (by decide)
  have hh (n : ℕ) : e ∘ (1 : Fin n → ℚ) = (1 : Fin n → E) := by ext; simp
  rw [hh] at h q
  exact ⟨E,inst,ht,e,h,neighbour h,fun he => (by decide : ¬ Fintype.card (Fin 4) ≤
    Fintype.card (Fin 3)) (q he)⟩

end Cassels
end QuadraticFormsAndSpinorGenera
