import CondensedAnalytic.OperatorIdeals.C1Deficit

noncomputable section
namespace CondensedAnalytic.OperatorIdeals.C1
set_option maxRecDepth 8192
open Finset CondensedAnalytic.LiquidTheory.Price
variable {P Q U V a L : ℝ}

def floorRate : ℝ := 27/16 - 1/10^110
def rate (P U : ℝ) := improved * potential P / root U

lemma improved_gt : 0 < improved :=
  by unfold improved K; exact mul_pos (root_pos (by norm_num)) (by norm_num)

lemma rate_gt (hp : 0 < P) (hu : 0 < U) : 0 < rate P U :=
  div_pos (mul_pos improved_gt (pow_pos (root_pos hp) _)) (root_pos hu)

lemma rate_pow (hp : 0 ≤ P) (hu : 0 < U) :
    rate P U ^ 3 = (27/16) * (1-1/10^120)^3 * P^2 / U := by
  rw [rate,div_pow,mul_pow,potential_cube hp,root_cube hu.le,improved,mul_pow,K,root_cube (by norm_num)]

lemma rate_compare (hp : 0 < P) (hu : 0 < U) (hq : 0 < Q) (hv : 0 < V)
    (hc : rate P U ^ 3 * V < 27/16 * Q^2) :
    floorRate * P^2 ≤ rate Q V ^ 3 * U ∧ P^2*V ≤ 2*(Q^2*U) := by
  rw [rate_pow hp.le hu,div_mul_eq_mul_div,div_lt_iff₀ hu] at hc
  rw [rate_pow hq.le hv,div_mul_eq_mul_div,le_div_iff₀ hv]
  have h₁ : (27:ℝ)/16*(1 - 1/10^120)^3 ≥ 1 := by norm_num
  have h₂ : (27:ℝ)/16*(1 - 1/10^120)^3 * (1 - 1/10^120)^3 ≥ floorRate := by
    norm_num [floorRate]
  have ha : 0 < (1-(1:ℝ)/10^120)^3 := by norm_num
  constructor
  · linarith only [mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ P^2 * V),
      mul_lt_mul_of_pos_right hc ha]
  linarith only [hc,mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ P^2*V),
    show 0 < Q^2 * U by positivity]

lemma concave_step (hp : 0 ≤ P) (hq : 0 ≤ Q) :
    2*(P-Q) ≤ 3 * root P * (potential P - potential Q) := by
  have hh : 0 ≤ (root P-root Q)^2 * (root P+2*root Q) :=
    mul_nonneg (sq_nonneg _) (add_nonneg (root_nn hp) (mul_nonneg (by norm_num) (root_nn hq)))
  unfold potential
  linarith only [hh,root_cube hp,root_cube hq]

lemma one_atom (ha : 0 < a) (hp : 0 < P) (hq : 0 ≤ Q) (hl : 0 < L)
    (hu : 0 < U) (he : P = Real.sqrt a + Q) (hb : L*(potential P - potential Q) < root a)
    (hr : floorRate*P^2 ≤ L^3*U) : unitBound P U a := by
  have hh := mul_le_mul_of_nonneg_left (concave_step hp.le hq) hl.le
  have ht := mul_lt_mul_of_pos_left hb (root_pos hp)
  have hs : 2*L*Real.sqrt a ≤ 3 * root P * root a := by
    linarith only [hh,ht,congrArg (fun z => L*z) he]
  have hz := pow_le_pow_left₀ (by positivity : 0 ≤ 2*L*Real.sqrt a) hs 3
  rw [mul_pow,mul_pow,mul_pow,mul_pow,root_cube hp.le,root_cube ha.le,
    pow_succ (Real.sqrt a) 2,Real.sq_sqrt ha.le] at hz
  have hx : 8 * L^3*Real.sqrt a ≤ 27*P := le_of_mul_le_mul_right (by linarith only [hz]) ha
  have hw := mul_le_mul_of_nonneg_right hr (Real.sqrt_nonneg a)
  have hs' : Real.sqrt a * P ≤ 3 * U := by
    have h₁ : (3:ℝ)/2 ≤ floorRate := by norm_num [floorRate]
    apply le_of_mul_le_mul_right _ hp
    linarith only [hw,mul_le_mul_of_nonneg_right h₁
      (by positivity : 0 ≤ P^2*Real.sqrt a),mul_le_mul_of_nonneg_right hx hu.le,
      mul_pos hp hu]
  have ha' := pow_le_pow_left₀ (by positivity : 0 ≤ Real.sqrt a*P) hs' 2
  rw [mul_pow,mul_pow,Real.sq_sqrt ha.le] at ha'
  unfold unitBound
  linarith only [ha']

lemma small_mass (hu : 0 < U) (hp : 0 < P) (hr : floorRate*P^2 ≤ L^3*U)
    (hd : U^3 ≤ (27/16*P^2-L^3*U)*(1000*P^4)) : light P U := by
  unfold light
  apply (pow_le_pow_iff_left₀ hu.le (by positivity) (by decide : 3 ≠ 0)).mp
  have hh : 1000*(27/16-floorRate) ≤ ((1:ℝ)/10^33)^3 := by norm_num [floorRate]
  linarith only [hd,mul_le_mul_of_nonneg_right hr (show 0 ≤ P^4 by positivity),
    mul_le_mul_of_nonneg_right hh (show 0 ≤ P^6 by positivity)]

variable {I J : Type} [DecidableEq I]
  {u : I → ℝ} {v : J → ℝ} {s : Finset I} {l : Finset J}

lemma rigid (hu : ∀ i, 0 ≤ u i) (hm : 0 < mass u s) (hl : 0 < L)
    (hb : Bad u s L 0) (hr : floorRate*(total u s)^2 ≤ L^3*mass u s) :
    light (total u s) (mass u s) ∧ ∀ i ∈ s, unitBound (total u s) (mass u s) (u i) := by
  have hp := total_pos hu hm
  refine ⟨small_mass hm hp hr (first_deficit hu hl hb hm),fun i hi => ?_⟩
  have ht := hb {i} (singleton_subset_iff.mpr hi) (by simp)
  rw [zero_add,pay,sum_singleton,sdiff_singleton_eq_erase] at ht
  have he : total u s = Real.sqrt (u i) + total u (s.erase i) := by
    exact (add_sum_erase s _ hi).symm
  exact one_atom (positive_of_bad hu hl hb i hi) hp (total_nn _ _) hl hm he ht hr

lemma failure_bad (h : ¬uniformCut u v s l) (hv : 0 < mass v l) :
    Bad u s (rate (total v l) (mass v l)) 0 := by
  intro t ht hn
  rw [zero_add,rate,div_mul_eq_mul_div,div_lt_iff₀ (root_pos hv),mul_right_comm improved]
  exact lt_of_not_ge (fun e => h ⟨t,ht,hn,e⟩)

end CondensedAnalytic.OperatorIdeals.C1
