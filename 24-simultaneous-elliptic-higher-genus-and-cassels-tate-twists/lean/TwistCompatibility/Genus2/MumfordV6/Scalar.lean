import TwistCompatibility.Genus2.MumfordV6.SquareTest

noncomputable section
namespace TwistCompatibility.Genus2.MumfordV6.Quadratic

open Polynomial PadicGeneral PadicGeneral.Mumford Elliptic.Odd PadicGeneral.Sampling
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {r : Fin 5 → ℚ_[p]} {e t w : ℚ_[p]}

/-- A finite arithmetic check using only square classes and valuations
in the ground field. The pair of coefficients multiplies by the rule T²=t. -/
def scalarTest (r : Fin 5 → ℚ_[p]) (e : ℚ_[p]) (q : ℚ_[p] × ℚ_[p]) : Prop :=
  let x := aeval (abscissa q.1 q.2) (polynomial r e)
  q.2 ≠ 0 ∧ cl q.2 ≠ 0 ∧ cl x.norm = 0 ∧
    if (cl q.2).1 = 0 then 4 ∣ x.norm.valuation
    else cl x.re = 0 ∨ cl x.re = cl q.2

theorem test_iff (hp : p ≠ 2) (he : e ≠ 0) (q : ℚ_[p] × ℚ_[p]) :
    valid r e q ↔ scalarTest r e q := by
  let x := aeval (abscissa q.1 q.2) (polynomial r e)
  have h0 : ¬ IsSquare q.2 ↔ q.2 ≠ 0 ∧ cl q.2 ≠ 0 :=
    ⟨fun h => ⟨center h,mt (square_iff hp (center h)).mpr h⟩,fun h => mt (cl_square h.1) h.2⟩
  have h₁ (h : ¬ IsSquare q.2) : x.norm ≠ 0 := by
    unfold x
    rw [polynomial,map_mul,map_prod,aeval_C,map_mul,
      QuadraticAlgebra.norm_algebraMap,map_prod]
    refine mul_ne_zero (pow_ne_zero _ he) (Finset.prod_ne_zero_iff.mpr ?_)
    intro i _
    rw [map_sub,aeval_X,aeval_C]
    exact offset_ne h (show (abscissa q.1 q.2).im ≠ 0 from one_ne_zero) _
  unfold valid scalarTest
  dsimp only
  rw [h0,← and_assoc (a := q.2 ≠ 0) (b := cl q.2 ≠ 0)]
  by_cases h : ¬ IsSquare q.2
  · have hx := h₁ h
    by_cases h' : (cl q.2).1 = 0
    · rw [ite_eq_left h',unramified hp h h' hx]
    rw [ite_eq_right h',ramified hp h h' hx]
  simp [mt h0.mpr h]

end TwistCompatibility.Genus2.MumfordV6.Quadratic
