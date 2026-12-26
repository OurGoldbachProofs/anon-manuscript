import CondensedCrown.UpperIntegral

/-! A quadratic lower support for the mass of the largest rows.
The surplus is a nonnegative cubic times a positive polynomial. -/

noncomputable section
namespace CondensedCrown.Cut
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total
open CondensedFrontier.Price
open CondensedZenith.Cost (deficit estimate_gap allowance)

set_option maxRecDepth 4500

def surplus (r a f : ℝ) :=
  18*r^3*(f*a - f*min a r) + (f*piece a r - f*(12*r^3*a-3*a^4))/2

lemma surplus_zero {r a f : ℝ} (ha : a ≤ r) : surplus r a f = 0 := by
  rw [surplus,min_eq_left ha,piece_right ha]
  ring

lemma cell_moment {r a f x U : ℝ} (hr : 0 ≤ r) (ha : r ≤ a) (hp : 0 < a)
    (hf : 0 ≤ f) (he : 3*f*a = 2*x) (hu : 2*U*a^3 ≤ x) :
    4*U*r^6 + surplus r a f ≤ 2*x*a^3 := by
  rw [surplus,piece,ite_eq_left ha,min_eq_right ha]
  apply le_of_mul_le_mul_right _ (pow_pos hp 3)
  have h : 0 ≤ 3/2*f*a*(a-r)^3*(a^3+3*a^2*r+6*a*r^2+2*r^3) := by
    have := sub_nonneg.mpr ha
    positivity
  linarith only [h,mul_le_mul_of_nonneg_right hu (pow_nonneg hr 6),
    congrArg (fun z => z*(a^6-r^6)) he]

variable {I : Type} [DecidableEq I] {u : I → ℝ} {s p : Finset I} {L r : ℝ}

lemma sum_surplus (h : Axis u s L) (r : ℝ) :
    (∑ i ∈ s, surplus r (rad u s L i) (fee u s L i)) =
      5*r^6 - 27/2*r^4 + 8*r^3 + 1/2 - 18*r^3*gap u s L r -
        (deficit u s L-reserve u s L r)/2 := by
  have h₁ : (∑ i ∈ s, fee u s L i * rad u s L i) = 2/3 := by
    calc
      _ = ∑ i ∈ s, 2/3*wid u s i := sum_congr rfl fun i hi => by linarith only [h.link hi]
      _ = _ := by rw [← mul_sum,sum_wid,height,div_self h.length.ne',mul_one]
  have h₂ : (∑ i ∈ s, fee u s L i * rad u s L i^4) = load u s L s/3 := by
    rw [← h.load_sum (Subset.refl s),sum_div]
    exact sum_congr rfl fun i hi => by linarith only [congrArg (fun z => z*rad u s L i^3) (h.link hi)]
  have hs : (∑ i ∈ s, fee u s L i * (12*r^3*rad u s L i - 3*rad u s L i^4)) =
      12*r^3*(2/3)-3*(load u s L s/3) := by
    rw [← h₁,← h₂,mul_sum,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  simp only [surplus,sum_add_distrib,← mul_sum,← sum_div,sum_sub_distrib,h₁,hs]
  unfold deficit reserve gap
  ring

lemma top_moment (h : Axis u s L) (hr : 0 ≤ r) (hp : p ⊆ s)
    (hlo : ∀ i ∈ p, r ≤ rad u s L i) (hhi : ∀ i ∈ s, i ∉ p → rad u s L i ≤ r) :
    (4*(p.card*density u s)+5)*r^6 - 27/2*r^4 + 8*r^3 + 1/2 - 18*r^3*gap u s L r -
      (deficit u s L-reserve u s L r)/2 ≤ mass u p/mass u s := by
  have hx := h.reserve_nn zero_le_one
  rw [h.reserve_one] at hx
  have hs := sum_le_sum (s := p) fun i hi => cell_moment hr (hlo i hi) (h.rad_pos (hp hi))
    (h.fee_pos (hp hi)).le (h.link (hp hi)) (h.wide (by linarith only [hx]) (hp hi))
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,h.load_sum hp] at hs
  have hz : (∑ i ∈ s \ p, surplus r (rad u s L i) (fee u s L i)) = 0 :=
    sum_eq_zero fun i hi => surplus_zero (hhi i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2)
  have hf := sum_surplus h r
  rw [← sum_sdiff hp,hz,zero_add] at hf
  have hm := mul_le_of_le_one_left (div_nonneg (mass_nn h.nn p) h.pos.le) (sub_nonneg.mp hx)
  have hpos := h.rate
  have hl := h.length
  have hp0 := h.pos
  have he : load u s L s * (mass u p/mass u s) = load u s L p := by unfold load; field_simp
  rw [he] at hm
  linarith only [hf,hs,hm]

def noise (e : ℝ) := 131/1000000+e/(702/1000)

lemma point_noise (h : Axis u s L) (hr : 83/100 ≤ r) (hr' : r ≤ 98/100) :
    r*gap u s L r ≤ noise (spent u s L) := by
  let b := 195/10000/r
  have hr₀ : 0 < r := by linarith
  have hb : 0 < b := by unfold b; positivity
  have he : b*r = 195/10000 := by unfold b; field_simp
  have ht : 35*b ≤ r := by
    apply le_of_mul_le_mul_right _ hr₀
    linarith only [he,pow_le_pow_left₀ (by norm_num) hr 2]
  have ht' : r+b ≤ 1 := by
    apply le_of_mul_le_mul_right _ hr₀
    linarith only [he,hr',mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hr')]
  have ha : (r+b)*b^2*r ≤ 393/1000000 := by
    linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ b^2*r by positivity),
      congrArg (fun z => z^2) he]
  have hw := CondensedApex.Roll.symmetric_area (r := r) h hb (by linarith)
  have hh := h.reserve_mono (show 0 ≤ r+b by linarith) ht'
  have hl := h.reserve_mono (show (0:ℝ) ≤ 4/5 by norm_num) (show 4/5 ≤ r-b by linarith)
  rw [h.reserve_one] at hh
  rw [he] at hw
  unfold noise spent deficit fund
  linarith only [hw,hh,hl,ha]

def curve (w e r : ℝ) :=
  (4*w+5)*r^6 - 27/2*r^4 + 8*r^3 + 1/2 - 18*r^2*noise e - e/2

lemma top_curve (h : Axis u s L) (hr : 83/100 ≤ r) (hr' : r ≤ 98/100)
    (hp : p ⊆ s) (hlo : ∀ i ∈ p, r ≤ rad u s L i)
    (hhi : ∀ i ∈ s, i ∉ p → rad u s L i ≤ r) :
    curve (p.card*density u s) (spent u s L) r ≤ mass u p/mass u s := by
  have hb := top_moment h (by linarith : 0 ≤ r) hp hlo hhi
  have hn := mul_le_mul_of_nonneg_left (point_noise h hr hr') (sq_nonneg r)
  have ha := h.reserve_mono (show (0:ℝ) ≤ 4/5 by norm_num) (show 4/5 ≤ r by linarith)
  unfold curve spent fund at *
  linarith only [hb,hn,ha]

end CondensedCrown.Cut
