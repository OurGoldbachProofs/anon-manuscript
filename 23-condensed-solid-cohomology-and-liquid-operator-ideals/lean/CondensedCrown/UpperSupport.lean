import CondensedCrown.UpperMoment

noncomputable section
namespace CondensedCrown.Cut
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total
open CondensedFrontier.Price
open CondensedZenith.Cost (deficit estimate_gap allowance)
open CondensedApex.Roll (cauchy_cost)

set_option maxRecDepth 5000

def velocity (w e x : ℝ) :=
  6*(4*w+5)*x^5 - 54*x^3 + 24*x^2 - 36*x*noise e

def Contact (w e z x : ℝ) : Prop :=
  83/100 ≤ x ∧ z ≤ curve w e x + velocity w e x * (83/100-x) ∧
  z ≤ curve w e x + velocity w e x * (98/100-x)

def Below (w e z : ℝ) : Prop :=
  z ≤ 326112/1000000 + 93568/100000*w ∧ z ≤ 4*w*(98/100)^6 ∧
  ∀ r, 83/100 ≤ r → r ≤ 98/100 → z ≤ curve w e r

lemma Contact.prove {w e z x : ℝ} (h : Contact w e z x)
    (hw : 44/1000 ≤ w) (he : e ≤ 1189/1000000)
    (h₁ : z ≤ 326112/1000000 + 93568/100000*w) (h₂ : z ≤ 4*w*(98/100)^6) :
    Below w e z := by
  refine ⟨h₁,h₂,?_⟩
  intro r hr hr'
  have hx := h.1
  have hg := affine_pair (y := velocity w e x) (z := curve w e x - velocity w e x * x-z)
    hr hr' (by linarith only [h.2.1]) (by linarith only [h.2.2])
  have hd : 0 ≤ curve w e r - curve w e x - velocity w e x * (r-x) := by
    let k := (4*w+5)*(r^4+2*r^3*x+3*r^2*x^2+4*r*x^3+5*x^4) -
      27/2*(r^2+2*r*x+3*x^2)+8*(r+2*x)-18*noise e
    have hp : 0 ≤ k := by
      obtain ⟨u,hu,hu'⟩ := exists_nonneg_add_of_le hw
      obtain ⟨a,ha,ha'⟩ := exists_nonneg_add_of_le hr
      obtain ⟨b,hb,hb'⟩ := exists_nonneg_add_of_le hx
      obtain ⟨d,hd,hd'⟩ := exists_nonneg_add_of_le he
      unfold k noise
      rw [← hu',← ha',← hb',show e=1189/1000000-d by linarith only [hd']]
      ring_nf
      positivity
    convert mul_nonneg (sq_nonneg (r-x)) hp using 1
    unfold k curve velocity
    ring
  linarith only [hd,hg]

lemma Below.mix {a b c d e f u : ℝ} (h : Below a b c) (k : Below d e f)
    (hu : 0 ≤ u) (hu' : u ≤ 1) :
    Below (u*a+(1-u)*d) (u*b+(1-u)*e) (u*c+(1-u)*f) := by
  have hw := sub_nonneg.mpr hu'
  refine ⟨?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left h.1 hu,mul_le_mul_of_nonneg_left k.1 hw]
  · linarith only [mul_le_mul_of_nonneg_left h.2.1 hu,mul_le_mul_of_nonneg_left k.2.1 hw]
  intro r hr hr'
  have hp := h.2.2 r hr hr'
  have hq := k.2.2 r hr hr'
  unfold curve noise at *
  linarith only [mul_le_mul_of_nonneg_left hp hu,mul_le_mul_of_nonneg_left hq hw]

variable {I : Type} [DecidableEq I] {u : I → ℝ} {s p : Finset I} {L r : ℝ}

lemma narrow (h : Axis u s L) (hd : deficit u s L ≤ 1189/1000000)
    (hp : p ⊆ s) (hw : p.card*density u s ≤ 161/1000) (hr₀ : 0 ≤ r) (hr : r ≤ 83/100)
    (hlo : ∀ i ∈ p, r ≤ rad u s L i) (hhi : ∀ i ∈ s, i ∉ p → rad u s L i ≤ r) :
    326112/1000000 + 93568/100000*(p.card*density u s) ≤ mass u p/mass u s := by
  let w := p.card*density u s
  have test {a b : ℝ} (ha : 0 ≤ a) (hl : a ≤ r) (hh : r ≤ b)
      (hb : 45/100 ≤ b) (hb' : b ≤ 97/100)
      (hfit : ((1132/1000-2*a^3)*(161/1000)+948/10000)*b ≤
        (1+b+b^2)*(b-3/2*(1595/1000000-b^4/3+b^2)))
      (hd' : 2*a^3 ≤ 1132/1000) :
      1132/1000*w + 948/10000 ≤ height u s p := by
    have hε : b*gap u s L b ≤ 1595/1000000 := by
      have hh' := estimate_gap h hb hb'
      unfold CondensedZenith.Cost.allowance at hh'
      linarith only [hh',hd]
    have hb₀ : 0 < b := by linarith only [hb]
    have hw₀ : 0 ≤ w := by have := den_pos h.nn h.pos; unfold w; positivity
    have htop := h.top_chord hr₀ hh hp hlo hhi
    apply le_of_mul_le_mul_right _ hb₀
    unfold w at *
    linarith only [hfit,mul_le_mul_of_nonneg_right htop hb₀.le,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hl 3) (mul_nonneg hw₀ hb₀.le),
      mul_le_mul_of_nonneg_left hε (show 0 ≤ 1+b+b^2 by positivity),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hd') (sub_nonneg.mpr hw)) hb₀.le]
  have hx : 1132/1000*w+948/10000 ≤ height u s p := by
    rcases le_total r (686/1000) with he|he
    · exact test le_rfl hr₀ he (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rcases le_total r (764/1000) with hf|hf
    · exact test (by norm_num) he hf (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rcases le_total r (796/1000) with hg|hg
    · exact test (by norm_num) hf hg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rcases le_total r (812/1000) with hi|hi
    · exact test (by norm_num) hg hi (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rcases le_total r (821/1000) with hj|hj
    · exact test (by norm_num) hi hj (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rcases le_total r (827/1000) with hk|hk
    · exact test (by norm_num) hj hk (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact test (by norm_num) hk hr (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold w at hx
  linarith only [hx,cauchy_cost h.nn h.pos p (172/100)]

lemma below_bound {Z : ℝ} (h : Axis u s L) (hd : deficit u s L ≤ 1189/1000000)
    (hp : p ⊆ s) (hw : p.card*density u s ≤ 161/1000) (hr : 0 ≤ r)
    (hlo : ∀ i ∈ p, r ≤ rad u s L i) (hhi : ∀ i ∈ s, i ∉ p → rad u s L i ≤ r)
    (hc : Below (p.card*density u s) (spent u s L) Z) :
    Z ≤ mass u p/mass u s := by
  rcases le_total r (83/100) with hl|hl
  · exact hc.1.trans (narrow h hd hp hw hr hl hlo hhi)
  rcases le_total r (98/100) with hh|hh
  · exact (hc.2.2 r hl hh).trans (top_curve h hl hh hp hlo hhi)
  have hx := h.reserve_nn zero_le_one
  rw [h.reserve_one] at hx
  have hm := sum_le_sum (s := p) fun i hi => mul_le_mul
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (hh.trans (hlo i hi)) 3)
      (show 0 ≤ 2*density u s by have := den_pos h.nn h.pos; positivity)).trans
      (h.wide (by linarith only [hx]) (hp hi)))
    (pow_le_pow_left₀ (by norm_num) (hh.trans (hlo i hi)) 3) (by norm_num)
    (div_nonneg (Real.sqrt_nonneg _) h.length.le)
  rw [sum_const,nsmul_eq_mul] at hm
  have hb : load u s L p ≤ mass u p/mass u s := by
    have hpos := h.rate
    have hh' := h.length
    have hp0 := h.pos
    have he : load u s L s * (mass u p/mass u s) = load u s L p := by unfold load; field_simp
    rw [← he]
    exact mul_le_of_le_one_left (div_nonneg (mass_nn h.nn p) h.pos.le) (sub_nonneg.mp hx)
  rw [← h.load_sum hp] at hb
  simp_rw [mul_assoc (2:ℝ)] at hb
  rw [← mul_sum] at hb
  linarith only [hm,hb,hc.2.1]

end CondensedCrown.Cut
