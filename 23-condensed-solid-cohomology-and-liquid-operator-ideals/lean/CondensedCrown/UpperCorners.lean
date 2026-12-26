import CondensedCrown.UpperPlan

noncomputable section
namespace CondensedCrown.Cut
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total
open CondensedFrontier.Price
open CondensedZenith.Cost (deficit)
open CondensedApex.Roll (interpolation)

set_option maxRecDepth 5000

variable {W : Band} {p : Rate} {A B w z e f x D : ℝ}

def Band.witness (W : Band) (p : Rate) (w e D : ℝ) :=
  ∃ z, W.R ≤ z ∧ Below w e z ∧ W.test p w e z D

lemma Band.witness.mix (h : W.witness p A e D) (k : W.witness p B f D)
    (hx : 0 ≤ x) (hx' : x ≤ 1) :
    W.witness p (x*A+(1-x)*B) (x*e+(1-x)*f) D := by
  obtain ⟨u,hu,hu',h₁⟩ := h
  obtain ⟨v,hv,hv',h₂⟩ := k
  have ht := sub_nonneg.mpr hx'
  refine ⟨_,?_,hu'.mix hv' hx hx',?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hu hx,mul_le_mul_of_nonneg_left hv ht]
  rcases hx.eq_or_lt with hx|hx
  · rw [← hx]
    simpa only [zero_mul,sub_zero,one_mul,zero_add] using h₂
  unfold Band.test target proceeds Rate.net Rate.gain at *
  linarith only [mul_lt_mul_of_pos_left h₁ hx,mul_le_mul_of_nonneg_left h₂.le ht]

lemma Band.corner.use (h : W.corner p w e) (hw : 44/1000 ≤ w) (he : e ≤ 1189/1000000)
    (hd : 0 ≤ D) (hd' : D ≤ W.D) : W.witness p w e D := by
  obtain ⟨z,a,hz,h₃,h₄,hc,h₁,h₂⟩ := h
  refine ⟨z,hz,hc.prove hw he h₃ h₄,?_⟩
  obtain ⟨x,hx,hx',hx₀⟩ := interpolation hd hd'
  have hx₁ : (1-x)*W.D=D := by simpa only [mul_zero,zero_add] using hx₀
  have hh : columnFee p.x D = x*columnFee p.x 0+(1-x)*columnFee p.x W.D := by
    rw [← hx₁]
    unfold columnFee allowed
    ring
  rcases hx.eq_or_lt with hx|hx
  · rw [← hx,sub_zero,one_mul] at hx₁
    exact hx₁ ▸ h₂
  unfold Band.test target proceeds Rate.net at h₁ h₂ ⊢
  rw [hh,← hx₁]
  linarith only [mul_lt_mul_of_pos_left h₁ hx,mul_le_mul_of_nonneg_left h₂.le (sub_nonneg.mpr hx')]

lemma Good.evaluate (h : Good W p) (ha : W.lo ≤ w) (hb : w ≤ W.hi)
    (he : 0 ≤ e) (he' : e ≤ 75/100000)
    (hd : 0 ≤ D) (hd' : D ≤ W.D) : W.witness p w e D := by
  obtain ⟨x,hx,hx',hx₀⟩ := interpolation he he'
  obtain ⟨u,hu,hu',hu₀⟩ := interpolation ha hb
  have h₁ := (h.left.1.use h.span.1 (by norm_num) hd hd').mix
    (h.left.2.use h.span.1 (by norm_num) hd hd') hx hx'
  have hw' := h.span.1.trans (ha.trans hb)
  have h₂ := (h.right.1.use hw' (by norm_num) hd hd').mix
    (h.right.2.use hw' (by norm_num) hd hd') hx hx'
  rw [hx₀,show x*W.lo+(1-x)*W.lo=W.lo by ring] at h₁
  rw [hx₀,show x*W.hi+(1-x)*W.hi=W.hi by ring] at h₂
  simpa only [hu₀,show u*e+(1-u)*e=e by ring] using h₁.mix h₂ hu hu'

lemma Good.promote (h : Good W p) (hz : x ≤ z)
    (hu : z ≤ 4012/1000*W.hi) (hx : W.R ≤ x) (hd : D ≤ W.D)
    (hc : W.test p w e x D) :
    W.R ≤ z ∧ p.gain W.R ≤ p.gain z ∧ p.gain z ≤ 12/100 ∧ W.test p w e z D := by
  have hm {x y : ℝ} (hxy : x ≤ y) : p.gain x ≤ p.gain y :=
    add_le_add_left (mul_le_mul_of_nonneg_left hxy h.domain.1) _
  refine ⟨hx.trans hz,hm (hx.trans hz),(hm hu).trans h.domain.2.2.2,hc.trans_le ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ h.radius.2.2.1.le
  have ha : columnFee p.x D ≤ columnFee p.x W.D := by
    unfold columnFee
    refine add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (sq_nonneg _))
    unfold allowed
    linarith only [hd]
  have hh : 0 ≤ highGain := by norm_num [highGain,weight]
  unfold proceeds Rate.net Rate.gain
  linarith only [mul_nonneg h.monotone.2 (sub_nonneg.mpr hz),
    mul_nonneg (mul_nonneg hh h.monotone.1) (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hz))]

variable {I : Type} [DecidableEq I] {u : I → ℝ} {s : Finset I} {L : ℝ}

lemma individual (h : Axis u s L) (hd : deficit u s L ≤ 1189/1000000)
    {i : I} (hi : i ∈ s) : u i ≤ 4012/1000*density u s*mass u s := by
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
  have hq : wid u s i ≤ 20025/10000*density u s := by
    have hu := den_pos h.nn h.pos
    unfold deficit at hd
    linarith only [hx,mul_le_mul_of_nonneg_right hd hw.le,
      mul_le_mul_of_nonneg_left (pow_le_one₀ (h.rad_pos hi).le (h.rad_le hi) (n := 3)) hu.le,hu]
  have hn := pow_le_pow_left₀ hw.le hq 2
  rw [he] at hn
  unfold density at *
  field_simp at hn ⊢
  linarith only [hn,sq_nonneg (mass u s)]


theorem Good.select (h : Good W p) (hu : Axis u s L) (hd : deficit u s L ≤ 1189/1000000)
    (he : spent u s L ≤ 75/100000) (hd₀ : 0 ≤ D) (hd₁ : D ≤ W.D)
    {n : ℕ} (hn : 0 < n) (hw : w = n*density u s) (ha : W.lo ≤ w) (hb : w ≤ W.hi) :
    ∃ l ⊆ s, l.card = n ∧
      let Z := mass u l/mass u s
      W.R ≤ Z ∧ p.gain W.R ≤ p.gain Z ∧ p.gain Z ≤ 12/100 ∧ W.test p w (spent u s L) Z D := by
  have hs := hu.length
  have hp := hu.pos
  have hlt := (hw.ge.trans hb).trans h.span.2.1
  have hc : n ≤ s.card := by
    apply Nat.cast_le (α := ℝ) |>.mp
    apply le_of_mul_le_mul_right _ hp
    unfold density at hlt
    field_simp at hlt
    linarith only [CondensedDeepExt.Price.width_mass hu.nn s,hlt,sq_nonneg (total u s)]
  obtain ⟨z,hz,hz',ht⟩ := h.evaluate ha hb (sub_nonneg.mpr (fund_bounds hu).2) he hd₀ hd₁
  obtain ⟨l,hl,hl',ho⟩ := widest (rad u s L) s hc
  obtain ⟨i,hi,hmin⟩ := exists_min_image l (rad u s L) (card_pos.mp (hl'.symm ▸ hn))
  have hv := below_bound hu hd hl (by rw [hl']; exact hlt) (hu.rad_pos (hl hi)).le hmin
    (ho i hi) (Z := z) (by rw [hl',← hw]; exact hz')
  have hg := sum_le_sum (s := l) (fun j hj => individual hu hd (hl hj))
  rw [sum_const,nsmul_eq_mul,hl'] at hg
  have hz'' : mass u l/mass u s ≤ 4012/1000 * W.hi := by
    rw [div_le_iff₀ hp]
    change (∑ j ∈ l, u j) ≤ 4012/1000 * W.hi * mass u s
    linarith only [hg,mul_le_mul_of_nonneg_right (hw.ge.trans hb) hp.le]
  exact ⟨l,hl,hl',h.promote hv hz'' hz hd₁ ht⟩

end CondensedCrown.Cut
