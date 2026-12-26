import CondensedApex.UpperSheet
import CondensedApex.UpperChart
import CondensedApex.UpperSavings

noncomputable section
namespace CondensedApex.Roll
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total
open CondensedFrontier.Price

set_option maxRecDepth 5000

variable {r s t R F z U : ℝ}
  {I : Type} [DecidableEq I] {u : I → ℝ} {l p : Finset I} {L D : ℝ}

lemma base_mono (hr : 0 < r) (hz : R ≤ z) : base r R ≤ base r z := by
  unfold base line
  linarith only [mul_le_mul_of_nonneg_left hz (slope_pos hr).le]

lemma point_cap (h : Axis u l L) (hd : 1-load u l L l ≤ 594/1000000)
    {i : I} (hi : i ∈ l) :
    u i ≤ 401/100*density u l*mass u l := by
  have h₁ := h.atom hi
  have h₂ := h.rad_le hi
  have hw : 0 < wid u l i := div_pos (Real.sqrt_pos.mpr
    (positive_of_bad h.nn h.rate h.expensive i hi)) h.length
  have hs : 0 < total u l := h.length
  have hp := h.pos
  have he : wid u l i ^ 2 = u i / (total u l)^2 := by
    rw [wid,div_pow,Real.sq_sqrt (h.nn i)]
  have hx : load u l L l * wid u l i = 2*density u l*rad u l L i^3 := by
    apply mul_right_cancel₀ hw.ne'
    rw [mul_assoc,← sq,he]
    unfold load density
    field_simp
    linarith only [h₁]
  have hq : wid u l i ≤ 2002/1000*density u l := by
    have hu := den_pos h.nn h.pos
    linarith only [hx,mul_le_mul_of_nonneg_right hd hw.le,
      mul_le_mul_of_nonneg_left (pow_le_one₀ (h.rad_pos hi).le h₂ (n := 3)) hu.le,hu]
  have hn := pow_le_pow_left₀ hw.le hq 2
  rw [he] at hn
  unfold density at *
  field_simp at hn ⊢
  linarith only [hn,sq_nonneg (mass u l)]

lemma choose_three (h : Axis u l L)
    (hd : 1-load u l L l + D ≤ 594/1000000) (hD : 222/1000*density u l^2 ≤ D)
    (hd' : 222/1000*density u l^2 ≤ 1-load u l L l)
    (ha : 184/10000 ≤ density u l) (hb : density u l ≤ 366/10000) :
    ∃ (p : Finset I) (r s t R F a : ℝ), p ⊆ l ∧ p.card = 3 ∧
    Triple r s t R F ∧ 0 < a ∧ a ≤ 49/100 ∧
    let Z := mass u p/mass u l
    R ≤ Z ∧ 0 < base r Z ∧ base r Z ≤ 1/10 ∧
    (∀ i ∈ p, 2*u i ≤ mass u p) ∧
    (bound (reserve u l L (3/4)) D)^5 <
      (12*(2/3*saving3 r s t R F (density u l) Z-2/7*base r Z*a^2))^5*a^6 := by
  obtain ⟨r,s,t,R,F,a,b,m,n,c,A,B,x,y,hA,hB,H⟩ := chart ha hb
  let d := 1-load u l L l
  let e := d-reserve u l L (3/4)
  have he : 0 ≤ e := by
    have hh := h.reserve_mono (a := 3/4) (b := 1) (by norm_num) (by norm_num)
    rw [h.reserve_one] at hh
    exact sub_nonneg.mpr hh
  have he' : e ≤ d := sub_le_self d (h.reserve_nn (by norm_num))
  have hd₀ : 1-load u l L l ≤ 594/1000000 :=
    by linarith only [hd,hD,sq_nonneg (density u l)]
  have hs := h.length
  have hp := h.pos
  have hc : 3 ≤ l.card := by
    apply Nat.cast_le (α := ℝ) |>.mp
    apply le_of_mul_le_mul_right _ hp
    unfold density at hb
    field_simp at hb
    push_cast
    linarith only [CondensedDeepExt.Price.width_mass h.nn l,hb,hp]
  have hf (z : ℝ) (hz : 8/10 ≤ z) (hz' : z ≤ 9795/10000) :
      3*density u l*m+n-tax e+tax e ≤ shape (3*density u l) z := by
    rw [sub_add_cancel,mul_comm (3*density u l)]
    exact chord_test (by linarith only [H.data.1] : (0:ℝ) ≤ 3*A)
      (by linarith only [hA]) (by linarith only [hB] : 3*density u l ≤ 3*B)
      H.left.1 H.right.1 hz hz'
  obtain ⟨p,hp',hc',hm⟩ := broad h hd₀ (by decide : 0 < 3) hc
    (show 3*density u l = (↑(3:ℕ):ℝ)*density u l by norm_num) (by linarith only [hb])
    (H.width hA hB he) (fun _ hz hz' => weighted_arc h hz hz') hf
  have hw := cauchy_cost h.nn h.pos p c
  rw [hc'] at hw
  push_cast at hw
  have hz : lower m n c (density u l) e ≤ mass u p/mass u l := by
    unfold lower
    linarith only [hw,mul_le_mul_of_nonneg_left hm H.data.2.1.le]
  have hz' := H.price hA hB he hd' hD hd he' hz
  have hc'' (i) (hi : i ∈ p) := point_cap h hd₀ (hp' hi)
  have hg := sum_le_sum hc''
  rw [sum_const,nsmul_eq_mul,hc'] at hg
  push_cast at hg
  have hupper : mass u p/mass u l ≤ 45/100 := by
    rw [div_le_iff₀ hp]
    change (∑ i ∈ p, u i) ≤ 45/100*mass u l
    linarith only [hg,mul_le_mul_of_nonneg_right hb hp.le,hp]
  have hlow : 802/100*density u l ≤ mass u p/mass u l := by
    exact le_trans (by linarith only [hB,H.triangle]) hz'.1
  refine ⟨p,r,s,t,R,F,a,hp',hc',H.valid,H.data.2.2.1,H.data.2.2.2.1,hz'.1,
    H.valid.domain.1.trans_le (base_mono H.valid.pos.1 hz'.1),
    (base_mono H.valid.pos.1 hupper).trans H.valid.domain.2,?_,?_⟩
  · intro i hi
    linarith only [hc'' i hi,(le_div_iff₀ hp).mp hlow]
  have hcancel : d-e = reserve u l L (3/4) := by unfold e; ring
  rw [← hcancel]
  exact hz'.2

end CondensedApex.Roll
