import CondensedDeepExt.PriceBound

noncomputable section

namespace CondensedFrontier.Price
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total

set_option maxRecDepth 4000

variable {I : Type} {u : I → ℝ} {s : Finset I} {L : ℝ}

structure Axis (u : I → ℝ) (s : Finset I) (L : ℝ) [DecidableEq I] : Prop where
  nn : ∀ i, 0 ≤ u i
  pos : 0 < mass u s
  rate : 0 < L
  expensive : Bad u s L 0

def height (u : I → ℝ) (s : Finset I) (p : Finset I) := total u p / total u s
def cost (u : I → ℝ) (s : Finset I) (L : ℝ) (p : Finset I) := pay u p / (L * credit u s)
def load (u : I → ℝ) (s : Finset I) (L : ℝ) (p : Finset I) :=
  L^3 * mass u p / (27/16 * (total u s)^2)

def wid (u : I → ℝ) (s : Finset I) (i : I) := Real.sqrt (u i) / total u s
def fee (u : I → ℝ) (s : Finset I) (L : ℝ) (i : I) := root (u i) / (L * credit u s)
def rad (u : I → ℝ) (s : Finset I) (L : ℝ) (i : I) :=
  2 * wid u s i / (3 * fee u s L i)
def small (u : I → ℝ) (s : Finset I) (L r : ℝ) :=
  s.filter (fun i => rad u s L i ≤ r)
def large (u : I → ℝ) (s : Finset I) (L r : ℝ) :=
  s.filter (fun i => r < rad u s L i)

lemma small_sub (r : ℝ) : small u s L r ⊆ s := filter_subset .. 
lemma large_sub (r : ℝ) : large u s L r ⊆ s := filter_subset .. 
lemma rem_large [DecidableEq I] (r : ℝ) : s \ large u s L r = small u s L r := by
  ext i
  simp [small,large]
  grind

lemma sum_wid (p : Finset I) : ∑ i ∈ p, wid u s i = height u s p := by
  simp only [wid,height,total,sum_div]

lemma sum_fee (p : Finset I) : ∑ i ∈ p, fee u s L i = cost u s L p := by
  simp only [fee,cost,pay,sum_div]

lemma height_nn (u : I → ℝ) (s p : Finset I) : 0 ≤ height u s p :=
  div_nonneg (total_nn ..) (total_nn ..)

lemma potential_tangent {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    3*r*potential t ≤ 2*t+r^3 := by
  unfold potential
  linarith only [mul_nonneg (sq_nonneg (r-root t))
    (add_nonneg hr (show 0 ≤ 2*root t from mul_nonneg (by norm_num) (root_nn ht))),root_cube ht]

variable [DecidableEq I]

lemma Axis.length (h : Axis u s L) : 0 < total u s := total_pos h.nn h.pos

lemma Axis.credit_pos (h : Axis u s L) : 0 < credit u s := pow_pos (root_pos h.length) _

lemma Axis.fee_pos (h : Axis u s L) {i : I} (hi : i ∈ s) : 0 < fee u s L i :=
  div_pos (root_pos (positive_of_bad h.nn h.rate h.expensive i hi)) (mul_pos h.rate h.credit_pos)

lemma Axis.cost_nn (h : Axis u s L) (p : Finset I) : 0 ≤ cost u s L p :=
  div_nonneg (sum_nonneg fun i _ => root_nn (h.nn i)) (mul_pos h.rate h.credit_pos).le

lemma Axis.rad_pos (h : Axis u s L) {i : I} (hi : i ∈ s) : 0 < rad u s L i :=
  div_pos (mul_pos (by norm_num) (div_pos (Real.sqrt_pos.mpr
    (positive_of_bad h.nn h.rate h.expensive i hi)) h.length)) (mul_pos (by norm_num) (h.fee_pos hi))

lemma Axis.link (h : Axis u s L) {i : I} (hi : i ∈ s) :
    3*fee u s L i * rad u s L i = 2*wid u s i :=
  mul_div_cancel₀ _ (mul_pos (by norm_num) (h.fee_pos hi)).ne'

lemma Axis.price (h : Axis u s L) (p : Finset I) (hp : p ⊆ s) :
    1 ≤ cost u s L p + potential (height u s (s \ p)) := by
  have he : potential (height u s (s \ p))*credit u s = credit u (s \ p) := by
    rw [credit,credit,show potential (height u s (s \ p))*potential (total u s) =
      potential (height u s (s \ p)*total u s) by
        unfold potential
        rw [root_mul (height_nn ..) h.length.le,mul_pow],height,div_mul_cancel₀ _ h.length.ne']
  rcases p.eq_empty_or_nonempty with rfl|hp'
  · have hone : potential 1 = 1 := by
      apply (pow_left_inj₀ (potential_nn _) zero_le_one (by decide : 3 ≠ 0)).mp
      rw [potential_cube zero_le_one,one_pow,one_pow]
    simp [height,cost,pay,div_self h.length.ne',hone]
  have hc := h.expensive p hp hp'
  apply le_of_mul_le_mul_right _ (mul_pos h.rate h.credit_pos)
  rw [add_mul,cost,div_mul_cancel₀ _ (mul_pos h.rate h.credit_pos).ne',mul_left_comm (potential _) L,he]
  linarith only [hc]

lemma Axis.rad_le (h : Axis u s L) {i : I} (hi : i ∈ s) : rad u s L i ≤ 1 := by
  have hp := h.price _ (singleton_subset_iff.mpr hi)
  have he : height u s (s \ {i}) + wid u s i = 1 := by
    rw [height,wid,← add_div,sdiff_singleton_eq_erase,add_comm,show Real.sqrt (u i) +
      total u (s.erase i) = total u s from add_sum_erase _ _ hi,div_self h.length.ne']
  rw [← sum_fee,sum_singleton] at hp
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0:ℝ)<3) (h.fee_pos hi))
  rw [h.link hi]
  linarith only [he,hp,potential_tangent zero_le_one (height_nn u s (s \ {i}))]

lemma Axis.atom (h : Axis u s L) {i : I} (hi : i ∈ s) :
    (total u s)^2 * (27/16) * (2*wid u s i * rad u s L i^3) = L^3*u i := by
  have hp := h.length
  have hc := h.credit_pos
  have hl := h.rate
  have hu : wid u s i ^ 2 = u i / (total u s)^2 := by
    rw [wid,div_pow,Real.sq_sqrt (h.nn i)]
  have he := mul_pow (3*fee u s L i) (rad u s L i) 3
  rw [h.link hi,mul_pow,mul_pow] at he
  rw [fee,div_pow,mul_pow,root_cube (h.nn i),show credit u s^3=(total u s)^2 from
    potential_cube hp.le] at he
  field_simp at he
  rw [eq_div_iff (sq_pos_of_pos hp).ne'] at hu
  rw [← hu] at he ⊢
  apply mul_left_cancel₀ (sq_pos_of_pos (div_pos
    (Real.sqrt_pos.mpr (positive_of_bad h.nn h.rate h.expensive i hi)) hp)).ne'
  change wid u s i ^ 2 * _ = wid u s i ^ 2 * _
  linarith only [congrArg (fun z => z * wid u s i) he]

lemma Axis.load_sum (h : Axis u s L) {p : Finset I} (hp : p ⊆ s) :
    ∑ i ∈ p, 2*wid u s i*rad u s L i^3 = load u s L p := by
  rw [load,eq_div_iff (by have := h.length; positivity),mul_comm,mul_comm (27/16:ℝ),
    mul_sum,mass,mul_sum]
  exact sum_congr rfl fun i hi => h.atom (hp hi)

end CondensedFrontier.Price
