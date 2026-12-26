import CondensedFrontier.PriceBound

noncomputable section

namespace CondensedApex.Scale
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total
open CondensedFrontier.Price

set_option maxRecDepth 4000

def price : ℝ := root (27/16*(1-12/100000))

lemma price_pos : 0 < price := root_pos (by norm_num)
lemma price_eq : price^3 = 27/16*(1-12/100000) := root_cube (by norm_num)

variable {I J : Type} {u : I → ℝ} {v : J → ℝ} {s p : Finset I} {t l : Finset J}
  {L N : ℝ}

def unitFee (u : I → ℝ) (s : Finset I) := price * credit u s/root (mass u s)
def budget (u : I → ℝ) (s : Finset I) (v : J → ℝ) (t : Finset J) :=
  price * credit u s * credit v t

lemma unit_pos (hu : ∀ i, 0 ≤ u i) (hs : 0 < mass u s) : 0 < unitFee u s :=
  div_pos (mul_pos price_pos (pow_pos (root_pos (total_pos hu hs)) _)) (root_pos hs)

lemma budget_pos (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j) (hs : 0 < mass u s)
    (ht : 0 < mass v t) : 0 < budget u s v t :=
  mul_pos (mul_pos price_pos (pow_pos (root_pos (total_pos hu hs)) _))
    (pow_pos (root_pos (total_pos hv ht)) _)

lemma fee_pay (hu : 0 < total u s) (hv : 0 < total v t) (hs : 0 < mass u s)
    (l : Finset J) :
    cost v t (unitFee u s) l * budget u s v t = root (mass u s) * pay v l := by
  have hc : 0 < credit u s := pow_pos (root_pos hu) _
  have hd : 0 < credit v t := pow_pos (root_pos hv) _
  have hp := root_pos hs
  have := price_pos
  unfold cost unitFee budget
  field_simp

lemma budget_cube (hu : 0 ≤ total u s) (hv : 0 ≤ total v t) :
    budget u s v t ^ 3 = 27/16*(1-12/100000)*(total u s)^2*(total v t)^2 := by
  rw [budget,mul_pow,mul_pow,price_eq,credit,credit,potential_cube hu,potential_cube hv]

lemma balanced (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hs : 0 < mass u s) (ht : 0 < mass v t) :
    load u s (unitFee v t) s*density v t=(1-12/100000)*density u s := by
  have hp := total_pos hu hs
  have hq := total_pos hv ht
  rw [load,unitFee,div_pow,mul_pow,price_eq,root_cube ht.le,credit,potential_cube hq.le]
  unfold density
  field_simp

def reserveCost (x y : ℝ) := 187/100*(1-x)+131/100*(1-y)

variable [DecidableEq I] [DecidableEq J]

lemma control (hu : Axis u s (unitFee v t)) (hv : Axis v t (unitFee u s)) :
    let X := load u s (unitFee v t) s
    let Y := load v t (unitFee u s) t
    1-X+(1-Y) ≤ 24/100000 ∧ 7*density u s ≤ 1628/10000 ∧
      (1-12/100000)*density v t ≤ density u s ∧
      1-Y+13/17*reserveCost X Y ≤ 482/1000000 ∧
      (14/100 ≤ 7*density u s → 1-Y+13/17*reserveCost X Y ≤ 432/1000000) := by
  have hx := (CondensedDeepExt.Price.ratio_constraints hu.nn hu.pos hu.rate hu.expensive).2
  have hy := (CondensedDeepExt.Price.ratio_constraints hv.nn hv.pos hv.rate hv.expensive).2
  let X := load u s (unitFee v t) s
  let Y := load v t (unitFee u s) t
  let U := density u s
  let V := density v t
  have hU : 0 < U := den_pos hu.nn hu.pos
  have hV : 0 < V := den_pos hv.nn hv.pos
  change X+2/9*U^2 ≤ 1 at hx
  change Y+2/9*V^2 ≤ 1 at hy
  have h₁ : X*V = (1-12/100000)*U := balanced hu.nn hv.nn hu.pos hv.pos
  have h₂ : Y*U = (1-12/100000)*V := balanced hv.nn hu.nn hv.pos hu.pos
  have hsum : 1-X+(1-Y) ≤ 24/100000 := by
    apply le_of_mul_le_mul_right _ (mul_pos hU hV)
    linarith only [congrArg (fun t => t*U) h₁,congrArg (fun t => t*V) h₂,sq_nonneg (U-V)]
  have hl : (1-12/100000)*U ≤ V := h₁.symm.le.trans
    (mul_le_of_le_one_left hV.le (by linarith only [hx,sq_nonneg U]))
  change 1-X+(1-Y) ≤ _ ∧ 7*U ≤ _ ∧ _*V ≤ U ∧ 1-Y+13/17*reserveCost X Y ≤ _ ∧
    (14/100 ≤ 7*U → 1-Y+13/17*reserveCost X Y ≤ _)
  unfold reserveCost
  refine ⟨hsum,?_,h₂.symm.le.trans
    (mul_le_of_le_one_left hU.le (by linarith only [hy,sq_nonneg V])),
    by linarith only [hsum,hx,sq_nonneg U],?_⟩
  · apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by norm_num)
    linarith only [pow_le_pow_left₀ (by norm_num; positivity) hl 2,hsum,hx,hy,sq_nonneg U]
  · intro h
    linarith only [hsum,hx,pow_le_pow_left₀ (by norm_num) h 2]

end CondensedApex.Scale
