import CondensedCrown.UpperPay

/-! For narrow columns the interpolation factor is proportional to the fourth
power of the radius. Its weighted sum can be priced by the reserve identity. -/

noncomputable section
namespace CondensedCrown.Cut
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total
open CondensedFrontier.Price
open CondensedZenith.Cost (deficit tail_line)

set_option maxRecDepth 4500

def turnOn (r : ℝ) := if 545/1000 < r then 1 else r^4/(545/1000)^4

lemma turn_range (r : ℝ) (hr : 0 ≤ r) : 0 ≤ turnOn r ∧ turnOn r ≤ 1 := by
  unfold turnOn
  split
  · exact ⟨zero_le_one,le_rfl⟩
  · rename_i h
    exact ⟨by positivity,(div_le_one (by norm_num)).mpr (pow_le_pow_left₀ hr (le_of_not_gt h) _)⟩

lemma turn_small (r : ℝ) : turnOn r ≤ r^4/(545/1000)^4 := by
  unfold turnOn
  split
  · rename_i h
    rw [le_div_iff₀ (by norm_num),one_mul]
    exact pow_le_pow_left₀ (by norm_num) h.le _
  exact le_rfl

variable {J : Type} [DecidableEq J] {v : J → ℝ} {t : Finset J} {N w : ℝ}

lemma tiny_load (h : Axis v t N) (hd : deficit v t N ≤ 1189/1000000) :
    load v t N (small v t N (1/5)) ≤ 84/100000 := by
  have hw := CondensedApex.Roll.symmetric_area h (r := 1/5) (b := 1/10)
    (by norm_num) (by norm_num)
  have hh := h.reserve_mono (show (0:ℝ) ≤ 1/5+1/10 by norm_num)
    (show (1:ℝ)/5+1/10 ≤ 1 by norm_num)
  rw [h.reserve_one] at hh
  have hl := h.reserve_nn (show (0:ℝ) ≤ 1/5-1/10 by norm_num)
  have ht := tail_line h (show (0:ℝ) ≤ 1/5 by norm_num) (show (1:ℝ) < 2 by norm_num)
  have hq : height v t (small v t N (1/5)) ≤ 525/10000 := by
    unfold deficit at hd
    linarith only [hw,hh,hl,ht,hd]
  have hf := sum_le_sum (s := small v t N (1/5)) fun i hi =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h.rad_pos (small_sub _ hi)).le
      (mem_filter.mp hi).2 3) (show 0 ≤ 2*wid v t i by
        exact mul_nonneg (by norm_num) (div_nonneg (Real.sqrt_nonneg _) h.length.le))
  rw [h.load_sum (small_sub _),← sum_mul,← mul_sum,sum_wid] at hf
  linarith only [hf,hq]

lemma load_four (h : Axis v t N) {b : Finset J} (hb : b ⊆ t) :
    (∑ j ∈ b, fee v t N j * rad v t N j^4) = load v t N b/3 := by
  rw [← h.load_sum hb,sum_div]
  exact sum_congr rfl fun j hj => by linarith only [congrArg (fun a => a*rad v t N j^3) (h.link (hb hj))]

lemma turned_total (h : Axis v t N) (x : ℝ) :
    (∑ j ∈ t, fee v t N j * (if x < rad v t N j then 1 else rad v t N j^4/(545/1000)^4)) =
    cost v t N (large v t N x) + load v t N (small v t N x)/(3*(545/1000)^4) := by
  rw [← sum_filter_add_sum_filter_not t (fun j => x < rad v t N j)]
  simp only [not_lt]
  apply congrArg₂ HAdd.hAdd
  · rw [← sum_fee]
    exact sum_congr rfl fun j hj => by rw [ite_eq_left (mem_filter.mp hj).2,mul_one]
  calc
    _ = (∑ j ∈ small v t N x, fee v t N j * rad v t N j^4)/(545/1000)^4 := by
      rw [sum_div]
      exact sum_congr rfl fun j hj => by
        rw [ite_eq_right (not_lt.mpr (mem_filter.mp hj).2),mul_div_assoc]
    _ = _ := by rw [load_four h (small_sub _)]; ring

lemma turned (h : Axis v t N) (hd : deficit v t N ≤ 1189/1000000) (hw : w ≤ 1/5) :
    794/1000 ≤ ∑ j ∈ large v t N w, fee v t N j*turnOn (rad v t N j) := by
  have hl : small v t N (1/5) ⊆ t := small_sub _
  have hz : (∑ j ∈ small v t N (1/5), fee v t N j*turnOn (rad v t N j)) =
      load v t N (small v t N (1/5))/(3*(545/1000)^4) := by
    rw [show load v t N (small v t N (1/5))/(3*(545/1000)^4) = (load v t N (small v t N (1/5))/3)/(545/1000)^4 by ring,← load_four h hl,sum_div]
    refine sum_congr rfl fun j hj => ?_
    have hx : rad v t N j ≤ 1/5 := (mem_filter.mp hj).2
    rw [turnOn,ite_eq_right (by linarith only [hx]),mul_div_assoc]
  have he := turned_total h (545/1000)
  change (∑ j ∈ t, fee v t N j * turnOn (rad v t N j)) = _ at he
  rw [← sum_sdiff (large_sub (u := v) (s := t) (L := N) (1/5)),rem_large,hz] at he
  have hs := sum_le_sum_of_subset_of_nonneg (f := fun j => fee v t N j*turnOn (rad v t N j))
    (show large v t N (1/5) ⊆ large v t N w from
      fun j hj => mem_filter.mpr ⟨(mem_filter.mp hj).1,hw.trans_lt (mem_filter.mp hj).2⟩)
    (fun j hj _ => mul_nonneg (h.fee_pos (large_sub w hj)).le
      (turn_range _ (h.rad_pos (large_sub w hj)).le).1)
  have hb := h.reserve_eq (545/1000)
  have hq := h.gap_nn (show (0:ℝ) ≤ 545/1000 by norm_num)
  rw [h.gap_eq] at hb hq
  have hm := h.reserve_mono (show (0:ℝ) ≤ 545/1000 by norm_num)
    (show (545:ℝ)/1000 ≤ 1 by norm_num)
  rw [h.reserve_one] at hm
  have ht := tiny_load h hd
  unfold deficit at hd
  norm_num at he hb hq
  exact le_trans (by linarith only [he,hb,hq,hm,hd,ht]) hs

end CondensedCrown.Cut
