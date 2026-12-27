import UniformFaltingsCHMAndHigherRankChabauty.UfcCounts
import UniformFaltingsCHMAndHigherRankChabauty.UfcFourDescent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ufc

open Polynomial
noncomputable section

theorem mordellFour (x y : ℚ) : y^2 = x^3 + 4 ↔ x = 0 ∧ (y = 2 ∨ y = -2) := by
  constructor
  · intro h
    by_cases hx : x = 0
    · exact ⟨hx, sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [h,hx]; norm_num)⟩
    let u := (x^3+16)/x^2
    let v := y*(x^3-32)/x^3
    have hu : u ≠ 0 := div_ne_zero (by nlinarith [sq_nonneg y]) (pow_ne_zero _ hx)
    have he : v^2 = u^3 - 108 := by
      unfold u v
      field_simp
      linear_combination (x^3-32)^2 * h
    exfalso
    apply noFourRational ((18+v)/(3*u)) ((18-v)/(3*u))
    field_simp
    linarith
  · rintro ⟨rfl,rfl|rfl⟩ <;> norm_num

theorem plusFour : exactPoints (simple 4) (four 2) 4 := by
  refine ⟨simpleSmooth (by norm_num), by decide, ?_⟩
  rintro ⟨_|x,y⟩
  · simp [four,simpleInfinity]
  · simp [four,simpleAffine,mordellFour]
    tauto

theorem viaReverseFour (x y : ℚ) (hx : x ≠ 0) (h : y^2 = 1 - 16*x^3) : False := by
  have he : (2*y)^2 = (-4*x)^3 + 4 := by linear_combination 4*h
  exact (mul_ne_zero (by norm_num) hx) ((mordellFour _ _).mp he).1

theorem minusSixteen : exactPoints (simple (-16)) {(none,1),(none,-1)} 2 := by
  refine ⟨simpleSmooth (by norm_num), by decide, ?_⟩
  rintro ⟨_|x,y⟩
  · simp [simpleInfinity]
  · simp only [simpleAffine, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      reduceCtorEq, false_and, or_self, iff_false]
    intro h
    by_cases hx : x = 0
    · rw [hx] at h
      nlinarith
    apply viaReverseFour (1/x^2) (y/x^3) (by positivity)
    field_simp
    linarith

theorem fourElliptic :
    ∃ S : Finset EChart, S.card = 3 ∧ ∀ P, P ∈ elliptic (cubic 1 0 0 4) ↔ P ∈ S := by
  refine ⟨{none,some (0,2),some (0,-2)},by decide,?_⟩
  rintro (_|⟨x,y⟩)
  · simp [elliptic]
  · simp [elliptic,cubic,mordellFour]
    tauto

theorem reverseMinusSixteen :
    ∃ S : Finset EChart, S.card = 3 ∧ ∀ P, P ∈ elliptic (cubic (-16) 0 0 1) ↔ P ∈ S := by
  refine ⟨{none,some (0,1),some (0,-1)},by decide,?_⟩
  rintro (_|⟨x,y⟩)
  · simp [elliptic]
  · by_cases hx : x = 0
    · simp [elliptic,cubic,hx]
    · simp [elliptic,cubic,hx]
      intro h
      exact viaReverseFour x y hx (by linarith)

theorem singularTrap (k : ℚ) :
    ¬ (X^6 + C k * X^2 : ℚ[X]).Separable := by
  rintro ⟨u,v,h⟩
  have e := congrArg (eval 0) h
  norm_num [derivative_mul,derivative_pow] at e

end

end Ufc
