import CondensedDeep.UpperOperator

noncomputable section

namespace CondensedDeepExt.Price
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total

set_option maxRecDepth 4000

variable {P Q U V L R : ℝ}

/-- Normalized price. -/
def factor : ℝ := 9999935 / 10000000
def price : ℝ := K * factor
def rate (P U : ℝ) : ℝ := price * potential P / root U

lemma price_pos : 0 < price :=
  mul_pos (root_pos (by norm_num : (0:ℝ) < 27/16)) (by norm_num [factor])

lemma price_cube : price^3 = 27/16*factor^3 := by
  rw [price,mul_pow,K,root_cube (by norm_num)]

lemma rate_pos (hp : 0 < P) (hu : 0 < U) : 0 < rate P U :=
  div_pos (mul_pos price_pos (pow_pos (root_pos hp) _)) (root_pos hu)

lemma rate_pow (hp : 0 < P) (hu : 0 < U) :
    rate P U ^ 3 = 27/16*factor^3*P^2/U := by
  rw [rate,div_pow,mul_pow,price_cube,potential_cube hp.le,root_cube hu.le]

def ratio (P U L : ℝ) := L^3*U/(27/16*P^2)

lemma ratio_identity (hp : 0 < P) : ratio P U L*(27/16*P^2) = L^3*U :=
  div_mul_cancel₀ _ (by positivity)

lemma ratios_mul (hp : 0 < P) (hq : 0 < Q) (hu : 0 < U) (hv : 0 < V) :
    ratio P U (rate Q V)*ratio Q V (rate P U) = factor^6 := by
  rw [ratio,ratio,rate_pow hq hv,rate_pow hp hu]
  field_simp

/-- For large slices the signed deficit on one axis limits the loss on the other. -/
lemma deficit_transfer {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : x*y = factor^6) (h₁ : x + 2/9*(U/P^2)^2 ≤ 1)
    (h₂ : y + 2/9*(V/Q^2)^2 ≤ 1)
    (hp : 0 < P) (hu : 0 < U)
    (hrel : factor^3*(U/P^2) ≤ V/Q^2) :
    U ≤ 94/10000*P^2 ∧
    (1-39/1000000 + 222/1000*(U/P^2)^2 ≤ x ∧
      1-39/1000000 + 222/1000*(U/P^2)^2 ≤ y) := by
  have hU := pow_le_pow_left₀ (show 0 ≤ factor^3*(U/P^2) by unfold factor; positivity) hrel 2
  rw [mul_pow] at hU
  have hdef : 2/9*factor^6*(U/P^2)^2 ≤ 1-y := by linarith only [h₂,hU]
  have hsum : 2*factor^3 ≤ x+y := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    linarith only [sq_nonneg (x-y),h]
  unfold factor at hsum hdef
  refine ⟨?_,?_⟩
  · rw [← div_le_iff₀ (sq_pos_of_pos hp)]
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by norm_num)
    linarith only [h₁,hdef,hsum]
  · constructor <;> linarith only [hsum,h₁,hdef,sq_nonneg (U/P^2)]

variable {I J : Type} [DecidableEq I] [DecidableEq J]
  {u : I → ℝ} {v : J → ℝ} {s : Finset I} {t : Finset J}

lemma ratio_constraints (hu : ∀ i, 0 ≤ u i) (hs : 0 < mass u s)
    (hl : 0 < L) (hh : Bad u s L 0) :
    0 < ratio (total u s) (mass u s) L ∧
    ratio (total u s) (mass u s) L + 2/9*(mass u s/(total u s)^2)^2 ≤ 1 := by
  have hp := total_pos hu hs
  have hd := bad_defect hu hs hl hh
  unfold ratio
  constructor
  · positivity
  field_simp
  linarith only [hd]

lemma mass_ratio (hp : 0 < P) (hq : 0 < Q) (hv : 0 < V)
    (h : ratio P U (rate Q V) ≤ 1) : factor^3*(U/P^2) ≤ V/Q^2 := by
  rw [ratio,rate_pow hq hv] at h
  field_simp at h ⊢
  linarith only [h]

end CondensedDeepExt.Price
