import CondensedApex.UpperTerms

noncomputable section

namespace CondensedApex.Scale
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total
open CondensedFrontier.Price

set_option maxRecDepth 4000

variable {I : Type} [DecidableEq I] {u : I → ℝ} {s : Finset I} {L : ℝ}

lemma local_estimate (h : Axis u s L) (hd : 1-load u s L s ≤ 24/100000)
    {r : ℝ} (hr : 65/100 ≤ r) (hr' : r ≤ 97/100) : r*gap u s L r ≤ 511/1000000 := by
  let b := 1/(50*r)
  have hr₀ : 0 < r := by linarith
  have hb : 0 < b := by unfold b; positivity
  have he : b*r = 1/50 := by unfold b; field_simp
  have ht : 20*b ≤ r := by
    apply le_of_mul_le_mul_right _ hr₀
    linarith only [he,pow_le_pow_left₀ (by norm_num) hr 2]
  have ht' : r+b ≤ 1 := by
    apply le_of_mul_le_mul_right _ hr₀
    linarith only [he,hr',mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hr')]
  have ha : (r+b)*b^2*r ≤ 21/50000 := by
    linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ b^2*r by positivity),
      congrArg (fun z => z^2) he]
  by_contra! hh
  have hg : (r+b)*b^2 ≤ gap u s L r := by
    apply le_of_mul_le_mul_right _ hr₀
    linarith only [ha,hh]
  have hw := h.gap_area hb ht ht' hg
  rw [h.reserve_one] at hw
  have hy : 36*(9/10)*(b*r)*(r*gap u s L r - (r+b)*b^2*r/3) ≤ 1-load u s L s := by
    apply le_of_mul_le_mul_left _ hb
    unfold primitive at hw
    linarith only [hw]
  rw [he] at hy
  linarith only [hy,ha,hd,hh]

lemma choose_size {U : ℝ} (hu : 0 < U) (hb : 7*U ≤ 1628/10000) :
    ∃ k : ℕ, 0 < k ∧ 7/100 ≤ (↑(7*k):ℝ)*U ∧ (↑(7*k):ℝ)*U ≤ 1628/10000 := by
  let k := ⌈1/(100*U)⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr (by positivity)
  refine ⟨k,hk,?_,?_⟩
  · have he := (div_le_iff₀ (show 0 < 100*U by positivity)).mp (Nat.le_ceil (1/(100*U)))
    push_cast
    change 1 ≤ (k:ℝ)*(100*U) at he
    linarith only [he]
  by_cases he : k = 1
  · simpa [he] using hb
  have hn : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
  have hlt : (k:ℝ) < 1/(100*U)+1 := Nat.ceil_lt_add_one (by positivity)
  rw [← sub_lt_iff_lt_add,lt_div_iff₀ (by positivity)] at hlt
  push_cast
  linarith only [hlt,mul_le_mul_of_nonneg_right hn hu.le]

lemma purchase (h : Axis u s L) (hd : 1-load u s L s ≤ 24/100000)
    (hb : 7*density u s ≤ 1628/10000) :
    ∃ (k : ℕ) (p : Finset I) (m R l c H t : ℝ), p ⊆ s ∧ p.card = 7*k ∧
      Terms m R l c H t ∧ R ≤ mass u p / mass u s ∧
      7*k*m^2*(mass u s)^2 ≤ (total u s)^2*mass u p := by
  obtain ⟨k,hk,hl,hr⟩ := choose_size (den_pos h.nn h.pos) hb
  obtain ⟨m,R,l,c,H,t,hR,B,hf⟩ := supply hl hr
  have hp := h.pos
  have hs := h.length
  have hn : 7*k ≤ s.card := by
    apply Nat.cast_le (α := ℝ) |>.mp
    apply le_of_mul_le_mul_right _ hp
    unfold density at hr
    field_simp at hr
    linarith only [CondensedDeepExt.Price.width_mass h.nn s,hr,sq_nonneg (total u s)]
  obtain ⟨p,hh,hc,he⟩ := widest (rad u s L) s hn
  obtain ⟨i,hi,hmin⟩ := exists_min_image p (rad u s L)
    (card_pos.mp (show 0 < p.card by omega))
  let z := rad u s L i
  have hz : 0 ≤ z := (h.rad_pos (hh hi)).le
  have hm' := B.mpos
  have hm : m*((↑(7*k):ℝ)*density u s) ≤ height u s p := by
    rcases le_total z (65/100) with h₁|h₁
    · have hw := h.top_chord hz h₁ hh hmin (he i hi)
      rw [hc] at hw
      have hq := local_estimate h hd (r := 65/100) le_rfl (by norm_num)
      linarith only [hw,hq,mul_le_mul_of_nonneg_left hr hm'.le,B.bound,
        mul_nonneg (show 0 ≤ (↑(7*k):ℝ)*density u s by linarith only [hl]) (pow_nonneg hz 3)]
    rcases le_total z (97/100) with h₂|h₂
    · have hw := h.top_chord hz le_rfl hh hmin (he i hi)
      rw [hc] at hw
      have he' := hf z h₁ h₂
      unfold shape at he'
      have hq := local_estimate h hd h₁ h₂
      apply le_of_mul_le_mul_right _ (show 0 < z by linarith)
      linarith only [mul_le_mul_of_nonneg_right hw hz,mul_le_mul_of_nonneg_right he' hz,
        mul_le_mul_of_nonneg_left hq (show 0 ≤ 1+z+z^2 by positivity),
        mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂),h₁]
    have hx := h.reserve_nn zero_le_one
    rw [h.reserve_one] at hx
    have he' := sum_le_sum (s := p) fun j hj =>
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (h₂.trans (hmin j hj)) 3)
        (show 0 ≤ 2*density u s by have := den_pos h.nn h.pos; positivity)).trans
        (h.wide (by linarith only [hx]) (hh hj))
    rw [sum_const,nsmul_eq_mul,hc,sum_wid] at he'
    linarith only [he',mul_le_mul_of_nonneg_right B.bound
      (show 0 ≤ (↑(7*k):ℝ)*density u s by linarith only [hl]),hl]
  have hq := CondensedDeepExt.Price.width_mass h.nn p
  rw [hc] at hq
  have hn' : (0:ℝ) < ↑(7*k) := by positivity
  have hm₀ := pow_le_pow_left₀ (mul_nonneg hm'.le (by linarith only [hl])) hm 2
  unfold density height at hm₀
  field_simp at hm₀
  have hw : (↑(7*k):ℝ)*m^2*mass u s^2 ≤ (total u s)^2*mass u p := by
    apply le_of_mul_le_mul_left _ hn'
    linarith only [hm₀,mul_le_mul_of_nonneg_right hq (sq_nonneg (total u s))]
  refine ⟨k,p,m,R,l,c,H,t,hh,hc,B,hR.trans ?_,by push_cast at hw; exact hw⟩
  unfold density
  field_simp
  linarith only [hw]

end CondensedApex.Scale
