import CondensedApex.UpperArea

noncomputable section

namespace CondensedApex.Roll
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total
open CondensedFrontier.Price

set_option maxRecDepth 4000

variable {I : Type} [DecidableEq I] {u : I → ℝ} {s p : Finset I} {L : ℝ}

lemma broad (h : Axis u s L) (hd : 1-load u s L s ≤ 594/1000000)
    {n : ℕ} (hn : 0 < n) (hc : n ≤ s.card)
    {w M e : ℝ} (hw : w = n*density u s) (hw' : w ≤ 129/1000)
    (hM : M ≤ 1879/1000*w)
    (ha : ∀ r : ℝ, 8/10 ≤ r → r ≤ 9795/10000 → (1+r+r^2)*3/2*gap u s L r ≤ e)
    (hF : ∀ r : ℝ, 8/10 ≤ r → r ≤ 9795/10000 → M+e ≤ shape w r) :
    ∃ p ⊆ s, p.card = n ∧ M ≤ height u s p := by
  obtain ⟨p,hp,he,ho⟩ := widest (rad u s L) s hc
  obtain ⟨i,hi,hmin⟩ := exists_min_image p (rad u s L) (card_pos.mp (he.symm ▸ hn))
  refine ⟨p,hp,he,?_⟩
  let z := rad u s L i
  have hz : 0 ≤ z := (h.rad_pos (hp hi)).le
  have hw₀ : 0 ≤ w := by rw [hw]; have := den_pos h.nn h.pos; positivity
  have chord (r : ℝ) (hr : z ≤ r) := h.top_chord hz hr hp hmin (ho i hi)
  simp only [he,← hw] at chord
  rcases le_total z (65/100) with h₁|h₁
  · linarith only [chord _ h₁,hM,hw',mul_nonneg hw₀ (pow_nonneg hz 3),
      local_arc h hd (r := 65/100) (by norm_num) (by norm_num)]
  rcases le_total z (74/100) with h₂|h₂
  · linarith only [chord _ h₂,hM,hw',mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) h₁ 3) hw₀,
      local_arc h hd (r := 74/100) (by norm_num) (by norm_num)]
  rcases le_total z (77/100) with h₂'|h₂'
  · linarith only [chord _ h₂',hM,hw',mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) h₂ 3) hw₀,
      local_arc h hd (r := 77/100) (by norm_num) (by norm_num)]
  rcases le_total z (8/10) with h₃|h₃
  · linarith only [chord _ h₃,hM,hw',mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) h₂' 3) hw₀,
      local_arc h hd (r := 8/10) (by norm_num) (by norm_num)]
  rcases le_total z (9795/10000) with h₄|h₄
  · have hh := hF z h₃ h₄
    unfold shape at hh
    linarith only [chord z le_rfl,ha z h₃ h₄,hh]
  have hx := h.reserve_nn zero_le_one
  rw [h.reserve_one] at hx
  have he' := sum_le_sum (s := p) fun j hj =>
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (h₄.trans (hmin j hj)) 3)
      (show 0 ≤ 2*density u s by have := den_pos h.nn h.pos; positivity)).trans
      (h.wide (by linarith only [hx]) (hp hj))
  rw [sum_const,nsmul_eq_mul,he,sum_wid] at he'
  linarith only [he',hM,hw,hw₀]

def contact (w x m : ℝ) : Prop :=
  65/100 ≤ x ∧ m ≤ shape w x + CondensedFrontier.Price.slope w x*(8/10-x) ∧
    m ≤ shape w x + CondensedFrontier.Price.slope w x*(9795/10000-x)

lemma shape_test {w x m : ℝ} (hw : 0 ≤ w) (h : contact w x m)
    {r : ℝ} (hr : 8/10 ≤ r) (hr' : r ≤ 9795/10000) : m ≤ shape w r := by
  have ha := affine_pair (y := CondensedFrontier.Price.slope w x)
    (z := shape w x - CondensedFrontier.Price.slope w x*x-m)
    hr hr' (by linarith only [h.2.1]) (by linarith only [h.2.2])
  linarith only [ha,shape_support hw h.1 (show 65/100 ≤ r by linarith)]

lemma chord_test {w a b x y m n : ℝ} (ha : 0 ≤ a) (hl : a ≤ w) (hr : w ≤ b)
    (hx : contact a x (m*a+n)) (hy : contact b y (m*b+n))
    {z : ℝ} (hz : 8/10 ≤ z) (hz' : z ≤ 9795/10000) : m*w+n ≤ shape w z := by
  have h₁ := shape_test ha hx hz hz'
  have h₂ := shape_test (ha.trans (hl.trans hr)) hy hz hz'
  unfold shape at h₁ h₂ ⊢
  linarith only [affine_pair (y := 2*z^3-m)
    (z := (1+z+z^2)*(1-3*z/2+z^3/2)-n) hl hr
    (by linarith only [h₁]) (by linarith only [h₂])]

omit [DecidableEq I] in
lemma cauchy_cost (hu : ∀ i, 0 ≤ u i) (hs : 0 < mass u s)
    (p : Finset I) (m : ℝ) :
    2*m*height u s p - m^2*(p.card*density u s) ≤ mass u p/mass u s := by
  have he := total_pos hu hs
  have hw := sum_le_sum (s := p) fun i _ => sq_nonneg
    (total u s*Real.sqrt (u i) - m*mass u s)
  simp only [mul_pow,sub_sq,Real.sq_sqrt (hu _),sum_add_distrib,sum_sub_distrib,
    ← mul_sum,← sum_mul,sum_const,nsmul_eq_mul] at hw
  unfold height density total mass at *
  field_simp
  linarith only [hw]

end CondensedApex.Roll
