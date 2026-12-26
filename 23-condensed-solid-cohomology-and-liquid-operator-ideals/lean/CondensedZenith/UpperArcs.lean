import CondensedZenith.UpperControl

/-! Debit estimates at variable density. -/
noncomputable section
namespace CondensedZenith.Cost
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total
open CondensedFrontier.Price
open CondensedApex.Roll (symmetric_area weighted_arc tax)

set_option maxRecDepth 4500

variable {I : Type} [DecidableEq I] {u : I → ℝ} {s : Finset I} {L r : ℝ}

def allowance (d : ℝ) := 216/1000000 + d/(864/1000)

lemma estimate_gap (h : Axis u s L) (hr : 45/100 ≤ r) (hr' : r ≤ 97/100) :
    r*gap u s L r ≤ allowance (deficit u s L) := by
  let b := 24/1000/r
  have hr₀ : 0 < r := by linarith
  have hb : 0 < b := by unfold b; positivity
  have he : b*r = 24/1000 := by unfold b; field_simp
  have ht : 8*b ≤ r := by
    apply le_of_mul_le_mul_right _ hr₀
    linarith only [he,pow_le_pow_left₀ (by norm_num) hr 2]
  have ht' : r+b ≤ 1 := by
    apply le_of_mul_le_mul_right _ hr₀
    linarith only [he,hr',mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hr')]
  have ha : (r+b)*b^2*r ≤ 648/1000000 := by
    linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ b^2*r by positivity),
      congrArg (fun z => z^2) he]
  have hw := symmetric_area (r := r) h hb (by linarith)
  have hh := h.reserve_mono (show 0 ≤ r+b by linarith) ht'
  rw [h.reserve_one] at hh
  rw [he] at hw
  unfold allowance deficit
  linarith only [hw,hh,ha,h.reserve_nn (show 0 ≤ r-b by linarith)]

lemma wide_rows (h : Axis u s L) (hd : deficit u s L ≤ 88/100000)
    {n : ℕ} (hn : 0 < n) (hc : n ≤ s.card)
    {w M k : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 1)
    (hw₀ : 0 ≤ w) (hw : w = (n-k)*density u s) (hw' : w ≤ 135/1000)
    (hM : M ≤ 1879/1000*w)
    (hF : ∀ r : ℝ, 8/10 ≤ r → r ≤ 9795/10000 → M+tax (spent u s L) ≤ shape w r) :
    ∃ p ⊆ s, p.card = n ∧ ∃ i ∈ p,
      M ≤ (1-k)*height u s p+k*height u s (p.erase i) := by
  obtain ⟨p,hp,he,ho⟩ := widest (rad u s L) s hc
  obtain ⟨i,hi,hmin⟩ := exists_min_image p (rad u s L) (card_pos.mp (he.symm ▸ hn))
  refine ⟨p,hp,he,i,hi,?_⟩
  let z := rad u s L i
  have hz : 0 ≤ z := (h.rad_pos (hp hi)).le
  let B := (1-k)*height u s p+k*height u s (p.erase i)
  have hn' : ((p.erase i).card:ℝ)=n-1 := by rw [card_erase_of_mem hi,he,Nat.cast_sub hn,Nat.cast_one]
  have hh : (p.erase i) ⊆ p := erase_subset i p
  have hq : ∀ j ∈ s, j ∉ p.erase i → rad u s L j ≤ z := by
    intro j hj hm
    by_cases e : j = i
    · rw [e]
    exact ho i hi j hj (fun h => hm (mem_erase.mpr ⟨e,h⟩))
  have chord (r : ℝ) (hr : z ≤ r) :
      2*w*z^3+(1+r+r^2)*(1-3/2*(gap u s L r-r^3/3+r)) ≤ B := by
    have h₁ := h.top_chord hz hr hp hmin (ho i hi)
    have h₂ := h.top_chord hz hr (hh.trans hp) (fun j hj => hmin j (hh hj)) hq
    rw [he] at h₁
    rw [hn'] at h₂
    unfold B
    rw [hw]
    linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hk'),
      mul_le_mul_of_nonneg_left h₂ hk]
  have test {a r : ℝ} (ha : 0 ≤ a) (hl : a ≤ z) (hr : z ≤ r)
      (hr₁ : 45/100 ≤ r) (hr₂ : r ≤ 97/100)
      (hfit : (1879/1000-2*a^3)*(135/1000)*r ≤
        (1+r+r^2)*(r-3/2*(124/100000-r^4/3+r^2)))
      (hd' : 2*a^3 ≤ 1879/1000) : M ≤ B := by
    have hε : r*gap u s L r ≤ 124/100000 := by
      have hh := estimate_gap h hr₁ hr₂
      unfold allowance at hh
      linarith only [hh,hd]
    have h₀ : 0 < r := by linarith only [hr₁]
    apply le_of_mul_le_mul_right _ h₀
    linarith only [hfit,mul_le_mul_of_nonneg_right (chord _ hr) h₀.le,
      mul_le_mul_of_nonneg_right hM h₀.le,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hl 3) (show 0 ≤ w*r by positivity),
      mul_le_mul_of_nonneg_left hε (show 0 ≤ 1+r+r^2 by positivity),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hd') (sub_nonneg.mpr hw')) h₀.le]
  rcases le_total z (65/100) with h₁|h₁
  · exact test le_rfl hz h₁ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_total z (74/100) with h₂|h₂
  · exact test (by norm_num) h₁ h₂ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_total z (77/100) with h₂'|h₂'
  · exact test (by norm_num) h₂ h₂' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_total z (8/10) with h₃|h₃
  · exact test (by norm_num) h₂' h₃ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_total z (9795/10000) with h₄|h₄
  · have hh := hF z h₃ h₄
    unfold shape spent deficit bank at hh
    linarith only [chord z le_rfl,weighted_arc h h₃ h₄,hh]
  have hx := h.reserve_nn zero_le_one
  rw [h.reserve_one] at hx
  have high (q : Finset I) (hq : q ⊆ p) :
      ↑q.card * (2*density u s*(9795/10000)^3) ≤ height u s q := by
    have he' := sum_le_sum (s := q) fun j hj =>
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (h₄.trans (hmin j (hq hj))) 3)
        (show 0 ≤ 2*density u s by have := den_pos h.nn h.pos; positivity)).trans
        (h.wide (by linarith only [hx]) (hp (hq hj)))
    rw [sum_const,nsmul_eq_mul,sum_wid] at he'
    exact he'
  have hl := high p (by rfl)
  have hl' := high _ hh
  rw [he] at hl
  rw [hn'] at hl'
  linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hk'),
    mul_le_mul_of_nonneg_left hl' hk,hM,hw,hw₀]

lemma individual (h : Axis u s L) (hd : deficit u s L ≤ 88/100000)
    {i : I} (hi : i ∈ s) : u i ≤ 401/100*density u s*mass u s := by
  have hw : 0 < wid u s i := div_pos (Real.sqrt_pos.mpr
    (positive_of_bad h.nn h.rate h.expensive i hi)) h.length
  have hs := h.length
  have hp := h.pos
  have he : wid u s i ^ 2 = u i / (total u s)^2 := by
    rw [wid,div_pow,Real.sq_sqrt (h.nn i)]
  have hx : load u s L s * wid u s i = 2*density u s*rad u s L i^3 := by
    apply mul_right_cancel₀ hw.ne'
    rw [mul_assoc,← sq,he]
    unfold load density
    field_simp
    linarith only [h.atom hi]
  have hq : wid u s i ≤ 2002/1000*density u s := by
    have hu := den_pos h.nn h.pos
    unfold deficit at hd
    linarith only [hx,mul_le_mul_of_nonneg_right hd hw.le,
      mul_le_mul_of_nonneg_left (pow_le_one₀ (h.rad_pos hi).le (h.rad_le hi) (n := 3)) hu.le,hu]
  have hn := pow_le_pow_left₀ hw.le hq 2
  rw [he] at hn
  unfold density at *
  field_simp at hn ⊢
  linarith only [hn,sq_nonneg (mass u s)]

end CondensedZenith.Cost
