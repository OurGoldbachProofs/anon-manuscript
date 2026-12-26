import CondensedApex.UpperTriple

noncomputable section
namespace CondensedApex.Roll
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total
open CondensedFrontier.Price

set_option maxRecDepth 5000

variable {r s t R F a b m n c A B x y d e D E U V z Z : ℝ}

lemma vertex.mix (h : vertex r s t R F a b m n c U e d)
    (k : vertex r s t R F a b m n c V E D)
    {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) :
    vertex r s t R F a b m n c (w*U+(1-w)*V) (w*e+(1-w)*E) (w*d+(1-w)*D) := by
  obtain ⟨h₁,h₂⟩ := h
  obtain ⟨k₁,k₂⟩ := k
  have ht := sub_nonneg.mpr hw'
  constructor
  · unfold lower tax at *
    linarith only [mul_le_mul_of_nonneg_left h₁ hw,mul_le_mul_of_nonneg_left k₁ ht]
  unfold test saving3 base line lower tax at h₂ k₂ ⊢
  rcases hw.eq_or_lt with hw|hw
  · rw [← hw]
    simpa only [zero_mul,sub_zero,one_mul,zero_add] using k₂
  linarith only [mul_lt_mul_of_pos_left h₂ hw,mul_le_mul_of_nonneg_left k₂.le ht]

lemma interpolation (h : A ≤ U) (k : U ≤ B) :
    ∃ w : ℝ, 0 ≤ w ∧ w ≤ 1 ∧ w*A+(1-w)*B=U := by
  rcases (h.trans k).eq_or_lt with he|he
  · exact ⟨1,zero_le_one,le_rfl,by linarith⟩
  exact ⟨(B-U)/(B-A),div_nonneg (by linarith) (by linarith),
    (div_le_one (by linarith)).mpr (by linarith),by field_simp; ring⟩

lemma face.eval (h : face r s t R F a b m n c U x d)
    (he : 0 ≤ e) (he' : e ≤ 594/1000000-d) :
    vertex r s t R F a b m n c U e (max d e) := by
  obtain ⟨_,_,h₁,h₂,h₃⟩ := h
  rcases le_total e d with hx|hx
  · obtain ⟨w,hw,hw',hz⟩ := interpolation he hx
    rw [max_eq_left hx]
    simpa only [show w*U+(1-w)*U=U by ring,hz,show w*d+(1-w)*d=d by ring] using
      h₁.mix h₂ hw hw'
  obtain ⟨w,hw,hw',hz⟩ := interpolation hx he'
  rw [max_eq_right hx]
  simpa only [show w*U+(1-w)*U=U by ring,hz] using h₂.mix h₃ hw hw'

lemma Sheet.eval (H : Sheet r s t R F a b m n c A B x y)
    (ha : A ≤ U) (hb : U ≤ B) (he : 0 ≤ e)
    (_hd : 222/1000*U^2 ≤ d) (hd' : 222/1000*U^2 ≤ D) (h : d+D ≤ 594/1000000) (hn : e ≤ d) :
    vertex r s t R F a b m n c U e (max (222/1000*A^2) e) := by
  have he' : e ≤ 594/1000000-222/1000*A^2 := by
    linarith only [hd',h,hn,pow_le_pow_left₀ H.data.1.le ha 2]
  obtain ⟨w,hw,hw',hz⟩ := interpolation ha hb
  have hm := (H.left.eval he he').mix (H.right.eval he he') hw hw'
  simpa only [hz,show ∀ z : ℝ, w*z+(1-w)*z=z by intro; ring] using hm

lemma Sheet.price (H : Sheet r s t R F a b m n c A B x y)
    (ha : A ≤ U) (hb : U ≤ B) (he : 0 ≤ e) (hd : 222/1000*U^2 ≤ d)
    (hd' : 222/1000*U^2 ≤ D) (h : d+D ≤ 594/1000000) (hn : e ≤ d)
    (hz : lower m n c U e ≤ Z) :
    R ≤ Z ∧ (bound (d-e) D)^5 < (12*(2/3*saving3 r s t R F U Z-2/7*base r Z*a^2))^5*a^6 := by
  obtain ⟨hR,ht⟩ := H.eval ha hb he hd hd' h hn
  refine ⟨hR.trans hz,?_⟩
  have hp := H.mono
  have hw : test r s t R F a b U (lower m n c U e) ≤ test r s t R F a b U Z := by
    unfold test saving3 base line at hp ⊢
    linarith only [mul_nonneg hp.le (sub_nonneg.mpr hz)]
  have hM : max (222/1000*A^2) e ≤ d :=
    max_le (by linarith only [hd,pow_le_pow_left₀ H.data.1.le ha 2]) hn
  let K := 12*(2/3*saving3 r s t R F U Z-2/7*base r Z*a^2)
  have hl : bound (d-e) D < K*b := by
    unfold test at hw ht
    unfold K bound
    linarith only [ht,hw,hM,h]
  have hb' := H.data.2.2.2.2.1
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left (le_trans (by
    unfold bound; linarith only [hd',hn,sq_nonneg U]) hl.le) hb'
  refine ((Odd.strictMono_pow (by decide : Odd 5)) hl).trans_le ?_
  change (K*b)^5 ≤ K^5*a^6
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left H.data.2.2.2.2.2 (pow_nonneg hK 5)

lemma Sheet.width (H : Sheet r s t R F a b m n c A B x y)
    (ha : A ≤ U) (hb : U ≤ B) (he : 0 ≤ e) :
    3*U*m+n-tax e ≤ 1879/1000*(3*U) := by
  have h₁ := H.left.2.1
  have h₂ := H.right.2.1
  unfold tax at *
  linarith only [he,affine_pair (y := 1879/1000*3-3*m) (z := 632/1000000-n) ha hb
    (by linarith only [h₁]) (by linarith only [h₂])]

end CondensedApex.Roll
