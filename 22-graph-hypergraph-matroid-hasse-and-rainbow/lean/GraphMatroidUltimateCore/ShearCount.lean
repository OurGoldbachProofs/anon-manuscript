import GraphMatroidUltimateCore.ShearBijection

/-!
Horizontal restrictions are disjoint. Their contribution and the whole
plane weight depend only on the one height where the affine slope vanishes.
-/

namespace GraphMatroidUltimate
open GraphMatroidFrontier Function
noncomputable section

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

open Finset

theorem shearCorrection (Y : K → V K) :
    frequencyI (shearVaried Y) = 1 - ∑ c, frequencyI (∀ i, (Y i).2 = c) := by
  by_cases h : shearVaried Y
  · have e (c : K) : frequencyI (∀ i, (Y i).2 = c) = 0 := by
      obtain ⟨i,j,hij⟩ := h
      have hn : ¬∀ i, (Y i).2 = c := fun he => hij ((he i).trans (he j).symm)
      simp [frequencyI,hn]
    rw [sum_eq_zero fun c _ => e c]
    simp [frequencyI,h]
  · have e (i : K) : (Y i).2 = (Y 0).2 := by
      by_contra he
      exact h ⟨i,0,he⟩
    rw [show frequencyI (shearVaried Y) = 0 by simp [frequencyI,h]]
    simp only [e,forall_const,frequencyI_eq,sub_self]

theorem shearAll (a : ShearData p) :
    (Nat.card (ShearChoices a) : ℤ) = frequencySum (frequencyHist (shearWeight a) (fun _ => True)) -
      ∑ c : K, frequencySum (frequencyHist (shearWeight a) (fun y => y.2 = c)) := by
  rw [← frequencySelect_card (shearWeight a) shearVaried]
  simp_rw [shearCorrection]
  simp only [frequencyLabel_count,forall_const,
    show frequencyI True = 1 by simp [frequencyI]]
  rw [← frequencySelect_linear (shearWeight a) (fun (c : K) y => frequencyI (∀ i, (y i).2 = c))]
  simp only [frequencySelect,mul_sub,sum_sub_distrib]

def shearSlope (a : ShearData p) (y : K) :=
  (a.m*y+a.w)/a.d - ((a.m+1)*y+(a.u+a.w))/(1+a.d)

def shearOffset (a : ShearData p) (y : K) :=
  shearTail (shearC a) y - shearTail (shearS a) y

def shearRoot (a : ShearData p) := (a.d*a.u-a.w)/(a.m-a.d)

theorem shearSlope_zero (a : ShearData p) (y : K) :
    shearSlope a y = 0 ↔ y = shearRoot a := by
  have hd := a.hd
  have he := a.he
  have hm := sub_ne_zero.mpr (shearDifferent a)
  rw [shearSlope,sub_eq_zero,div_eq_div_iff hd he,shearRoot,eq_div_iff hm]
  constructor <;> intro h <;> linear_combination h

theorem shearAffine (a : ShearData p) (x y : K) :
    shearWeight a (x,y) = shearSlope a y*x + shearOffset a y := by
  simp only [shearWeight,shearPhase,shearSlope,shearOffset,shearC,shearS]
  ring

theorem shearExcept (f : K → ℤ) (r : K) (x : ℤ) (h : ∀ y, y ≠ r → f y = x) :
    (∑ y, f y) = ((p : ℤ)-1)*x + f r := by
  have e (y : K) : f y = x + if y = r then f r - x else 0 := by
    by_cases he : y = r
    · rw [he,ite_eq_left rfl]; ring
    · rw [ite_eq_right he,h y he,add_zero]
  have he := sum_congr (rfl : (univ : Finset K) = univ) (fun y _ => e y)
  rw [he,sum_add_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  simp
  ring

theorem shearLevel (a : ShearData p) (y : K) :
    frequencySum (frequencyHist (shearWeight a) (fun x => x.2 = y)) =
    frequencyUnivariate (fun t => shearSlope a y*t + shearOffset a y) := by
  have he := frequencyLine_hist (shearWeight a) (some 0,y)
  rw [show frequencyOn (some (0 : K),y) = (fun x => x.2 = y) by
    funext x; simp [frequencyOn,frequencyCoord]] at he
  simp only [frequencyParam,zero_mul,add_zero,shearAffine] at he
  rw [frequencyUnivariate,he]

theorem shearLevel_sum (a : ShearData p) :
    (∑ y : K, frequencySum (frequencyHist (shearWeight a) (fun x => x.2 = y))) =
      frequencyIsoWeight p := by
  simp only [shearLevel]
  rw [shearExcept _ (shearRoot a) ((p.factorial : ℤ)^2) ?_]
  · simp only [(shearSlope_zero a _).mpr rfl,zero_mul,zero_add,
      frequencyConstant_profile,frequencyIsoWeight]
  · intro y h
    exact frequencyLinear_profile _ _ (mt (shearSlope_zero a y).mp h)

theorem shearProfile (a : ShearData p) :
    frequencyHist (shearWeight a) (fun _ => True) =
      fun t => (p : ℤ)-1 + if t=shearOffset a (shearRoot a) then (p : ℤ)*1 else 0 := by
  funext t
  simp only [frequencyHist,and_true,Fintype.sum_prod_type,shearAffine]
  rw [sum_comm,shearExcept _ (shearRoot a) 1 ?_]
  · simp only [(shearSlope_zero a _).mpr rfl,zero_mul,zero_add,sum_const,card_univ,ZMod.card,
      nsmul_eq_mul,mul_one]
    simp [frequencyI,eq_comm]
  · intro y h
    let e := (Equiv.mulLeft₀ (shearSlope a y) (mt (shearSlope_zero a y).mp h)).trans
      (Equiv.addRight (shearOffset a y))
    refine (Equiv.sum_comp e (fun v => frequencyI (v=t))).trans ?_
    simpa only [one_mul] using frequencyI_weight t (fun _ => 1)

theorem shearMaps_count (hp : 5 ≤ p) (a : ShearData p) :
    (Nat.card (ShearMaps a) : ℤ) = regularShearCount (0 : K) := by
  rw [Nat.card_congr (shearEquiv hp a),shearAll,shearLevel_sum,shearProfile,regularShearCount]
  let b := shearOffset a (shearRoot a)
  rw [← frequencyAffine _ 1 b one_ne_zero]
  simp [b]

end
end GraphMatroidUltimate
