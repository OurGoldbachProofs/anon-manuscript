import CondensedZenith.UpperPlan

noncomputable section
namespace CondensedZenith.Cost
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total
open CondensedFrontier.Price
open CondensedApex.Roll (tax shape_test cauchy_cost interpolation)

set_option maxRecDepth 5000

variable {W : Window} {p : Rebate} {A B w z e f x : ℝ}

lemma Window.check.mix (h : W.check p A e) (k : W.check p B f)
    (hx : 0 ≤ x) (hx' : x ≤ 1) :
    W.check p (x*A+(1-x)*B) (x*e+(1-x)*f) := by
  rcases hx.eq_or_lt with hx|hx
  · rw [← hx]
    simpa only [zero_mul,sub_zero,one_mul,zero_add] using k
  have ht := sub_nonneg.mpr hx'
  obtain ⟨h₁,h₂⟩ := h
  obtain ⟨k₁,k₂⟩ := k
  constructor
  · unfold Window.bound tax at *
    linarith only [mul_le_mul_of_nonneg_left h₁ hx.le,mul_le_mul_of_nonneg_left k₁ ht]
  unfold proceeds Rebate.net Rebate.gain Window.bound tax target at h₂ k₂ ⊢
  linarith only [mul_lt_mul_of_pos_left h₂ hx,mul_le_mul_of_nonneg_left k₂.le ht]

lemma Window.side.evaluate (h : W.side p w x) (he : 0 ≤ e) (he' : e ≤ W.d) :
    W.check p w e := by
  obtain ⟨u,hu,hu',hz⟩ := interpolation he he'
  simpa only [show u*w+(1-u)*w=w by ring,hz] using h.2.2.1.mix h.2.2.2 hu hu'

lemma Valid.evaluate (h : Valid W p) (ha : W.lo ≤ w) (hb : w ≤ W.hi)
    (he : 0 ≤ e) (he' : e ≤ W.d) : W.check p w e := by
  obtain ⟨u,hu,hu',hz⟩ := interpolation ha hb
  simpa only [show u*e+(1-u)*e=e by ring,hz] using
    (h.left.evaluate he he').mix (h.right.evaluate he he') hu hu'

lemma Valid.width (h : Valid W p) (ha : W.lo ≤ w) (hb : w ≤ W.hi) (he : 0 ≤ e) :
    W.m*w+W.n-tax e ≤ 1879/1000*((1-W.k/3)*w) := by
  have h₁ := h.left.2.1
  have h₂ := h.right.2.1
  unfold tax at *
  linarith only [he,affine_pair (y := 1879/1000*(1-W.k/3)-W.m) (z := 632/1000000-W.n) ha hb
    (by linarith only [h₁]) (by linarith only [h₂])]

lemma Valid.promote (h : Valid W p) (hw : W.bound w e ≤ z)
    (hu : z ≤ 401/100 * W.hi) (hcheck : W.check p w e) :
    W.R ≤ z ∧ p.gain W.R ≤ p.gain z ∧ p.gain z ≤ 1/10 ∧
      (1-4/5*p.gain W.R)*target e < W.b*proceeds (p.gain z) (p.net w z) W.a := by
  have hz := hcheck.1.trans hw
  have hm {x y : ℝ} (hx : x ≤ y) : p.gain x ≤ p.gain y :=
    add_le_add_left (mul_le_mul_of_nonneg_left hx h.domain.1) _
  refine ⟨hz,hm hz,(hm hu).trans h.domain.2.2,hcheck.2.trans_le ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ h.radius.2.2.1.le
  unfold proceeds Rebate.net Rebate.gain
  linarith only [mul_nonneg h.increasing (sub_nonneg.mpr hw)]

variable {I : Type} [DecidableEq I] {u : I → ℝ} {s : Finset I} {L : ℝ}

theorem Valid.select (h : Valid W p) (hu : Axis u s L) (hd : deficit u s L ≤ 88/100000)
    (he' : deficit u s L ≤ W.d) {n : ℕ} (hn : 0 < n) (hk : W.k = 0 ∨ n = 3)
    (hw : w = n*density u s) (ha : W.lo ≤ w) (hb : w ≤ W.hi) :
    ∃ l ⊆ s, l.card = n ∧
      let Z := mass u l/mass u s
      W.R ≤ Z ∧ p.gain W.R ≤ p.gain Z ∧ p.gain Z ≤ 1/10 ∧
      (1-4/5*p.gain W.R)*target (spent u s L) < W.b*proceeds (p.gain Z) (p.net w Z) W.a := by
  have hs := hu.length
  have hp := hu.pos
  have hc : n ≤ s.card := by
    apply Nat.cast_le (α := ℝ) |>.mp
    apply le_of_mul_le_mul_right _ hp
    have hlt := (hw.ge.trans hb).trans h.span.2.1
    unfold density at hlt
    field_simp at hlt
    linarith only [CondensedDeepExt.Price.width_mass hu.nn s,hlt,sq_nonneg (total u s)]
  have hn' : 0 ≤ spent u s L := sub_nonneg.mpr (bank_bounds hu).2
  have hn'' : spent u s L ≤ W.d := (sub_le_self _ (bank_bounds hu).1).trans he'
  have hn₀ : 0 ≤ 1-W.k/3 := by linarith only [h.skew.2]
  have hw₀ := h.span.1.le.trans ha
  have hw₁ : (1-W.k/3)*w=(↑n-W.k)*density u s := by
    rw [hw]
    rcases hk with h|h <;> rw [h] <;> norm_num; ring
  have hw₂ : (1-W.k/3)*w ≤ 135/1000 :=
    (mul_le_of_le_one_left hw₀ (by linarith only [h.skew.1])).trans (hb.trans h.span.2.1)
  obtain ⟨l,hl,hl',i,hi,hm⟩ := wide_rows hu hd hn hc h.skew.1 h.skew.2 (mul_nonneg hn₀ hw₀)
    hw₁ hw₂ (h.width ha hb hn') (fun r hr hr' => by
      rw [sub_add_cancel]
      have h₁ := shape_test (mul_nonneg hn₀ h.span.1.le) h.left.1 hr hr'
      have h₂ := shape_test (mul_nonneg hn₀ (hw₀.trans hb)) h.right.1 hr hr'
      unfold shape at h₁ h₂ ⊢
      linarith only [affine_pair (y := 2*(1-W.k/3)*r^3-W.m)
        (z := (1+r+r^2)*(1-3*r/2+r^3/2)-W.n) ha hb
        (by linarith only [h₁]) (by linarith only [h₂])])
  have hw' := cauchy_cost hu.nn hu.pos (l.erase i) W.c
  have hw'' := cauchy_cost hu.nn hu.pos {i} (W.c*(1-W.k))
  have hr : ((l.erase i).card:ℝ)=n-1 := by rw [card_erase_of_mem hi,hl',Nat.cast_sub hn,Nat.cast_one]
  rw [hr] at hw'
  rw [card_singleton,Nat.cast_one] at hw''
  have hh : height u s l = height u s {i} + height u s (l.erase i) := by
    rw [height,height,height,← add_div]
    congr 1
    simp only [total,sum_singleton]
    exact (add_sum_erase l (fun j => Real.sqrt (u j)) hi).symm
  have hh' : mass u l/mass u s = mass u {i}/mass u s + mass u (l.erase i)/mass u s := by
    rw [← add_div]
    congr 1
    simp only [mass,sum_singleton,add_sum_erase l _ hi]
  have hz : W.bound w (spent u s L) ≤ mass u l/mass u s := by
    have hsize : (1-(2*W.k-W.k^2)/3)*w=(↑n-1+(1-W.k)^2)*density u s := by
      rw [hw]
      rcases hk with h|h <;> rw [h] <;> norm_num; ring
    rw [hh] at hm
    rw [Window.bound,hsize,hh']
    linarith only [hw',hw'',mul_le_mul_of_nonneg_left hm h.span.2.2.1.le]
  have hg := sum_le_sum (s := l) (fun i hi => individual hu hd (hl hi))
  rw [sum_const,nsmul_eq_mul,hl'] at hg
  have hz' : mass u l/mass u s ≤ 401/100 * W.hi := by
    rw [div_le_iff₀ hp]
    change (∑ i ∈ l, u i) ≤ 401/100 * W.hi * mass u s
    linarith only [hg,mul_le_mul_of_nonneg_right (hw.ge.trans hb) hp.le]
  exact ⟨l,hl,hl',h.promote hz hz' (h.evaluate ha hb hn' hn'')⟩

end CondensedZenith.Cost
