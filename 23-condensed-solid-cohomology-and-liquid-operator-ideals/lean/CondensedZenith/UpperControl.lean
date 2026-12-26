import CondensedZenith.UpperTranspose

noncomputable section
namespace CondensedZenith.Cost
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total
open CondensedFrontier.Price

set_option maxRecDepth 4500

def price : ℝ := root (27/16*(1-44/100000))
lemma price_pos : 0 < price := root_pos (by norm_num)
lemma price_eq : price^3 = 27/16*(1-44/100000) := root_cube (by norm_num)

variable {I J : Type} {u : I → ℝ} {v : J → ℝ} {s : Finset I} {t : Finset J}
  {L N : ℝ}

def factor (u : I → ℝ) (s : Finset I) := price * credit u s/root (mass u s)
def totalCost (u : I → ℝ) (s : Finset I) (v : J → ℝ) (t : Finset J) :=
  price * credit u s * credit v t

lemma totalCost_symm : totalCost u s v t = totalCost v t u s := by unfold totalCost; ring

lemma totalCost_pos (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hs : 0 < mass u s) (ht : 0 < mass v t) : 0 < totalCost u s v t :=
  mul_pos (mul_pos price_pos (pow_pos (root_pos (total_pos hu hs)) _))
    (pow_pos (root_pos (total_pos hv ht)) _)

lemma cost_total (hu : 0 < total u s) (hv : 0 < total v t) (hs : 0 < mass u s)
    (l : Finset J) :
    cost v t (factor u s) l * totalCost u s v t = root (mass u s) * pay v l := by
  have hc : 0 < credit u s := pow_pos (root_pos hu) _
  have hd : 0 < credit v t := pow_pos (root_pos hv) _
  have hp := root_pos hs
  have := price_pos
  unfold cost factor totalCost
  field_simp

lemma load_density (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hs : 0 < mass u s) (ht : 0 < mass v t) :
    load u s (factor v t) s*density v t=(1-44/100000)*density u s := by
  have hp := total_pos hu hs
  have hq := total_pos hv ht
  rw [load,factor,div_pow,mul_pow,price_eq,root_cube ht.le,credit,potential_cube hq.le]
  unfold density
  field_simp

def deficit (u : I → ℝ) (s : Finset I) (L : ℝ) := 1-load u s L s
def bank (u : I → ℝ) (s : Finset I) (L : ℝ) := reserve u s L (3/4)
def spent (u : I → ℝ) (s : Finset I) (L : ℝ) := deficit u s L - bank u s L

variable [DecidableEq I] [DecidableEq J]

lemma bank_bounds (h : Axis u s L) :
    0 ≤ bank u s L ∧ bank u s L ≤ deficit u s L := by
  have hb := h.reserve_mono (show (0:ℝ) ≤ 3/4 by norm_num) (show (3:ℝ)/4 ≤ 1 by norm_num)
  rw [h.reserve_one] at hb
  exact ⟨h.reserve_nn (by norm_num),hb⟩

structure Bounds (U V d D : ℝ) : Prop where
  small : d + D ≤ 88/100000
  limit : U ≤ 4452/100000
  compare : (1-44/100000)*V ≤ U
  first : 222/1000*U^2 ≤ d
  second : 222/1000*U^2 ≤ D

lemma balance (hu : Axis u s (factor v t)) (hv : Axis v t (factor u s)) :
    Bounds (density u s) (density v t) (deficit u s (factor v t)) (deficit v t (factor u s)) := by
  have hx := (CondensedDeepExt.Price.ratio_constraints hu.nn hu.pos hu.rate hu.expensive).2
  have hy := (CondensedDeepExt.Price.ratio_constraints hv.nn hv.pos hv.rate hv.expensive).2
  let X := load u s (factor v t) s
  let Y := load v t (factor u s) t
  let U := density u s
  let V := density v t
  have hU : 0 < U := den_pos hu.nn hu.pos
  have hV : 0 < V := den_pos hv.nn hv.pos
  change X+2/9*U^2 ≤ 1 at hx
  change Y+2/9*V^2 ≤ 1 at hy
  have h₁ : X*V = (1-44/100000)*U := load_density hu.nn hv.nn hu.pos hv.pos
  have h₂ : Y*U = (1-44/100000)*V := load_density hv.nn hu.nn hv.pos hu.pos
  have hsum : 1-X+(1-Y) ≤ 88/100000 := by
    apply le_of_mul_le_mul_right _ (mul_pos hU hV)
    linarith only [congrArg (fun t => t*U) h₁,congrArg (fun t => t*V) h₂,sq_nonneg (U-V)]
  have hl : (1-44/100000)*U ≤ V := h₁.symm.le.trans
    (mul_le_of_le_one_left hV.le (by linarith only [hx,sq_nonneg U]))
  have hsq := pow_le_pow_left₀ (by norm_num; positivity) hl 2
  change Bounds U V (1-X) (1-Y)
  refine ⟨hsum,?_,h₂.symm.le.trans
    (mul_le_of_le_one_left hU.le (by linarith only [hy,sq_nonneg V])),
    by linarith only [hx,sq_nonneg U],by linarith only [hsq,hy,sq_nonneg U]⟩
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by norm_num)
  linarith only [hsq,hsum,hx,hy,sq_nonneg U]

end CondensedZenith.Cost
