import CondensedFrontier.PriceBands

noncomputable section

namespace CondensedFrontier.Price
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total

set_option maxRecDepth 4000

variable {I : Type} {u : I → ℝ} {s p : Finset I} {L a b m H t R w : ℝ}

def density (u : I → ℝ) (s : Finset I) := mass u s/(total u s)^2

lemma widest (f : I → ℝ) (s : Finset I) {n : ℕ} (hn : n ≤ s.card) :
    ∃ p ⊆ s, p.card = n ∧ ∀ i ∈ p, ∀ j ∈ s, j ∉ p → f j ≤ f i := by
  classical
  induction n generalizing s with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨x,hx,hmax⟩ := exists_max_image s f (card_pos.mp (by omega))
    obtain ⟨p,hp,hc,he⟩ := ih (s.erase x) (by rw [card_erase_of_mem hx]; omega)
    have hx' : x ∉ p := fun h => notMem_erase _ _ (hp h)
    refine ⟨insert x p,insert_subset hx (hp.trans (erase_subset ..)),by simp [hx',hc],?_⟩
    intro i hi j hj hne
    rcases mem_insert.mp hi with rfl|hi
    · exact hmax j hj
    have he' := mt mem_insert.mpr hne
    exact he i hi j (mem_erase.mpr ⟨fun h => he' (.inl h),hj⟩) (fun h => he' (.inr h))

lemma cell_width {c r x f U z : ℝ} (hc : 0 ≤ c) (hr : c ≤ r)
    (hx : 0 ≤ x) (hz : c ≤ z) (hz' : z ≤ 1) (hz₀ : 0 < z)
    (he : 3*f*z = 2*x) (hw : 2*U*z^3 ≤ x) (hu : 0 ≤ U) :
    2*U*c^3 + (1+r+r^2)*(x-3/2*(f*min z r)) ≤ x := by
  rcases le_total z r with h|h
  · rw [min_eq_left h,show x-3/2*(f*z) = 0 by linarith only [he],mul_zero,add_zero]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc hz 3) (by positivity)).trans hw
  rw [min_eq_right h]
  apply le_of_mul_le_mul_right _ (pow_pos hz₀ 3)
  have hr₀ := hc.trans hr
  have hy := mul_le_mul_of_nonneg_right hw (pow_nonneg hr₀ 3)
  have hp := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc hr 3)
    (show 0 ≤ 2*U*z^3 by positivity)
  have he' : 0 ≤ x*(z-r)*(r*z*(1-z)+r^2*(1-z^2)) := by
    have := sub_nonneg.mpr h
    have := sub_nonneg.mpr hz'
    have hq : 0 ≤ 1-z^2 := sub_nonneg.mpr (pow_le_one₀ hz₀.le hz')
    positivity
  linarith only [he',hy,hp,congrArg (fun y => y*(1+r+r^2)*r*z^2) he]

lemma Band.shape_bound (B : Band a b m H t R) (hl : a ≤ w) (hr : w ≤ b)
    (hh : ∀ x : ℝ, 65/100 ≤ x → x ≤ 97/100 → m*w+245/100000 ≤ shape w x)
    {c r q : ℝ} (hc : 0 ≤ c) (he : r = max c (65/100)) (hn : c ≤ 97/100)
    (hq : r*q ≤ 48/100000) :
    m*w ≤ 2*w*c^3 + (1+r+r^2)*(1-3/2*(q-r^3/3+r)) := by
  have hw := B.left.le.trans hl
  have hv := mul_le_mul_of_nonneg_right hr B.density.le
  have ht := B.short
  rw [mul_comm m w]
  rcases le_total c (65/100) with h|h
  · rw [max_eq_right h] at he
    rw [he] at hq ⊢
    linarith only [show 0 ≤ w*c^3 by positivity,hq,ht,hv]
  rw [max_eq_left h] at he
  rw [← he] at h hn
  rw [he] at h hn hq ⊢
  have hg := hh c h hn
  unfold shape at hg
  apply le_of_mul_le_mul_right _ (show 0 < c by linarith)
  have h₁ := mul_le_mul_of_nonneg_left hq (show 0 ≤ 1+c+c^2 by positivity)
  have h₂ := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hn)
  linarith only [h₁,h₂,h,mul_le_mul_of_nonneg_right hg hc]

variable [DecidableEq I]

lemma Axis.wide (h : Axis u s L) (hx : load u s L s ≤ 1) {i : I} (hi : i ∈ s) :
    2*density u s*rad u s L i^3 ≤ wid u s i := by
  have hp := h.length
  have he : 2*wid u s i*rad u s L i^3 = load u s L s*u i/mass u s := by
    have hm := h.pos
    unfold load
    field_simp
    linarith only [h.atom hi]
  have hw : wid u s i ^ 2 = u i / (total u s)^2 := by
    rw [wid,div_pow,Real.sq_sqrt (h.nn i)]
  have hw' : 0 < wid u s i :=
    div_pos (Real.sqrt_pos.mpr (positive_of_bad h.nn h.rate h.expensive i hi)) hp
  apply le_of_mul_le_mul_left _ hw'
  rw [← sq,hw,density]
  have hpos := h.pos
  field_simp at he ⊢
  linarith only [he,mul_le_mul_of_nonneg_right hx (h.nn i)]

lemma Axis.top_chord (h : Axis u s L) {c r : ℝ} (hc : 0 ≤ c) (hr : c ≤ r)
    (hp : p ⊆ s) (hlo : ∀ i ∈ p, c ≤ rad u s L i)
    (hhi : ∀ i ∈ s, i ∉ p → rad u s L i ≤ c) :
    2*(p.card*density u s)*c^3+(1+r+r^2)*(1-3/2*(gap u s L r-r^3/3+r)) ≤ height u s p := by
  have hx := h.reserve_nn zero_le_one
  rw [h.reserve_one] at hx
  let z := fun i => wid u s i-3/2*(fee u s L i*min (rad u s L i) r)
  have hz : ∑ i ∈ p, z i = 1-3/2*(gap u s L r-r^3/3+r) := by
    have he : ∑ i ∈ s \ p, z i = 0 := by
      refine sum_eq_zero fun i hi => ?_
      obtain ⟨hi',hi''⟩ := mem_sdiff.mp hi
      unfold z
      rw [min_eq_left ((hhi i hi' hi'').trans hr)]
      linarith only [h.link hi']
    have hs : ∑ i ∈ p, z i = ∑ i ∈ s, z i := by rw [← sum_sdiff hp,he,zero_add]
    rw [hs]
    unfold z gap
    rw [sum_sub_distrib,← mul_sum,sum_wid,height,div_self h.length.ne']
    ring
  have hm := sum_le_sum (s := p) fun i hi => cell_width hc hr
    (show 0 ≤ wid u s i from div_nonneg (Real.sqrt_nonneg _) h.length.le) (hlo i hi)
    (h.rad_le (hp hi)) (h.rad_pos (hp hi)) (h.link (hp hi))
    (h.wide (by linarith only [hx]) (hp hi)) (div_nonneg h.pos.le (sq_nonneg _))
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,hz,sum_wid] at hm
  linarith only [hm]

lemma Axis.top (h : Axis u s L) (hd : 1-load u s L s ≤ 21/100000) {n : ℕ}
    (hn : 0 < n) (hle : n ≤ s.card) (B : Band a b m H t R)
    (hl : a ≤ n*density u s) (hr : n*density u s ≤ b)
    (hh : ∀ x : ℝ, 65/100 ≤ x → x ≤ 97/100 → m*(n*density u s)+245/100000 ≤ shape (n*density u s) x) :
    ∃ p ⊆ s, p.card = n ∧ m*(n*density u s) ≤ height u s p := by
  obtain ⟨p,hp,hc,he⟩ := widest (rad u s L) s hle
  obtain ⟨i,hi,hmin⟩ := exists_min_image p (rad u s L) (card_pos.mp (hc.symm ▸ hn))
  refine ⟨p,hp,hc,?_⟩
  let c := rad u s L i
  have hc' : 0 ≤ c := (h.rad_pos (hp hi)).le
  have hw := h.top_chord hc' (le_max_left c (65/100)) hp hmin (he i hi)
  rw [hc] at hw
  rcases le_total c (97/100) with hc''|hc''
  · exact (B.shape_bound hl hr hh hc' rfl hc'' (h.local_gap hd (le_max_right ..)
      (max_le hc'' (by norm_num)))).trans hw
  have hn' := pow_le_pow_left₀ (by norm_num) hc'' 3
  have hb := B.ceiling
  have ha := h.top_chord hc' le_rfl hp hmin (he i hi)
  rw [hc] at ha
  have hm : 0 ≤ (1+c+c^2)*(1-3/2*(gap u s L c-c^3/3+c)) := by
    apply mul_nonneg (by positivity)
    unfold gap
    have he' := sum_le_sum (s := s) fun j hj => show fee u s L j * min (rad u s L j) c ≤
        2/3*wid u s j by
      have hz := mul_le_mul_of_nonneg_left (min_le_left (rad u s L j) c) (h.fee_pos hj).le
      linarith only [hz,h.link hj]
    rw [← mul_sum,sum_wid,height,div_self h.length.ne'] at he'
    linarith only [he']
  have hnn := B.left.le.trans hl
  linarith only [ha,hm,mul_le_mul_of_nonneg_right hb hnn,mul_le_mul_of_nonneg_left hn' hnn,hnn]

end CondensedFrontier.Price
