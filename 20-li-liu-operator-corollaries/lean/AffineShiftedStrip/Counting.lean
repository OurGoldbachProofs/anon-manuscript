import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AffineShiftedStrip
open Finset

namespace Counting
open Polynomial
variable {K : Type*} [Field K] {n m g d : ℕ} {h c A B R Q W : K[X]}

/-- Degree layer of leading coefficient b. -/
def layer (n : ℕ) (b : K) (A : K[X]) : Prop :=
  A.degree = n ∧ A.leadingCoeff = b

theorem layer_ne {b : K} (ha : layer n b A) : A ≠ 0 :=
  fun e => by simpa [e] using ha.1

theorem layer_pow (n : ℕ) : layer n 1 (X ^ n : K[X]) :=
  ⟨degree_X_pow n, leadingCoeff_X_pow n⟩

theorem layer_mul {b k : K} (ha : layer n b A) (hb : layer m k B) :
    layer (n+m) (b*k) (A*B) := by
  simp only [layer,degree_mul,ha.1,hb.1,Nat.cast_add,leadingCoeff_mul,ha.2,hb.2,and_self]

theorem layer_shift {b : K} (ha : layer n b A) (hr : R.degree < n) :
    layer n b (A + R) := by
  have h' : R.degree < A.degree := ha.1.symm ▸ hr
  exact ⟨(degree_add_eq_left_of_degree_lt h').trans ha.1,
    (leadingCoeff_add_of_degree_lt' h').trans ha.2⟩

theorem layer_diff {b : K} (ha : layer n b A) (hb : layer n b B) :
    (A - B).degree < n := by
  have h' := degree_sub_lt_left (ha.1.trans hb.1.symm) (layer_ne ha) (ha.2.trans hb.2.symm)
  rwa [ha.1] at h'

theorem layer_iff_diff {b : K} (ha : layer n b A) :
    layer n b B ↔ (B - A).degree < n := by
  refine ⟨fun hb => layer_diff hb ha, fun hb => ?_⟩
  simpa using layer_shift ha hb

theorem high_term (hh : layer d 1 h) (hw : W ≠ 0) :
    (d : WithBot ℕ) ≤ (h * W).degree := by
  rw [degree_mul,hh.1,degree_eq_natDegree hw,← Nat.cast_add]
  exact Nat.cast_le.mpr (Nat.le_add_right _ _)

theorem factor_layer (hh : layer d 1 h) {b : K} :
    layer n b (h*W) ↔ d ≤ n ∧ layer (n-d) b W := by
  constructor
  · intro hw
    have hn := right_ne_zero_of_mul (layer_ne hw)
    have he := hw.1
    rw [degree_mul,hh.1,degree_eq_natDegree hn,← Nat.cast_add, Nat.cast_inj] at he
    have hl := hw.2
    rw [leadingCoeff_mul,hh.2,one_mul] at hl
    exact ⟨by omega, by rw [degree_eq_natDegree hn,Nat.cast_inj]; omega,hl⟩
  · rintro ⟨hd,hw⟩
    simpa only [Nat.add_sub_of_le hd, one_mul] using layer_mul hh hw

theorem small_factor (hh : layer d 1 h) (hw : W ≠ 0) :
    (h*W).degree < n ↔ d ≤ n ∧ W.degree < ↑(n-d) := by
  rw [degree_mul,hh.1,degree_eq_natDegree hw,← Nat.cast_add,
    Nat.cast_lt,Nat.cast_lt]
  omega

theorem low_quotient (hh : layer d 1 h) (hr : R.degree < d)
    (he : c*A = h*Q + R) (hn : n < d) :
    layer n 1 (c*A+h*W) ↔ W = -Q ∧ layer n 1 R := by
  rw [he,show h*Q + R + h*W = h*(W+Q)+R by ring]
  by_cases hq : W+Q = 0
  · simp [eq_neg_of_add_eq_zero_left hq]
  · have hgt := high_term hh hq
    have hd := degree_add_eq_left_of_degree_lt (hr.trans_le hgt)
    have hn' : (n : WithBot ℕ) < (h*(W+Q) + R).degree := by
      rw [hd]
      exact lt_of_lt_of_le (WithBot.coe_lt_coe.mpr hn) hgt
    have hw : W ≠ -Q := fun e => hq (by rw [e,neg_add_cancel])
    simp [layer,hw,hn'.ne']

theorem high_quotient (hh : layer d 1 h) (hr : R.degree < d)
    (he : c*A = h*Q + R) (hn : d ≤ n) :
    layer n 1 (c*A+h*W) ↔ layer (n-d) 1 (W+Q) := by
  rw [he,show h*Q + R + h*W = h*(W+Q)+R by ring]
  have hhq := factor_layer (W := W+Q) (n := n) (b := 1) hh
  rw [and_iff_right hn] at hhq
  rw [← hhq]
  have hr' := hr.trans_le (WithBot.coe_le_coe.mpr hn)
  constructor
  · intro h'
    have hh' : (-R).degree < n := by rw [degree_neg]; exact hr'
    simpa using layer_shift h' hh'
  · exact fun h' => layer_shift h' hr'

theorem fixed_input (hh : layer d 1 h) :
    layer n 1 (c*A+h*W) ↔
      if d ≤ n then layer (n-d) 1 (W + (c*A) /ₘ h)
      else W = -((c*A) /ₘ h) ∧ layer n 1 ((c*A) %ₘ h) := by
  have hm : h.Monic := hh.2
  have hr := degree_modByMonic_lt (c*A) hm
  rw [hh.1] at hr
  have he := (modByMonic_add_div (c*A) h).symm.trans (add_comm _ _)
  split
  · exact high_quotient hh hr he ‹_›
  · exact low_quotient hh hr he (Nat.lt_of_not_ge ‹_›)

theorem below_modulus (hh : layer d 1 h) (hc : layer g 1 c) (ha : layer m 1 A)
    (hn : n < d) (hl : m+g < d) :
    layer n 1 (c*A+h*W) ↔ W = 0 ∧ n = m+g := by
  have hx : layer (m+g) 1 (c*A) := by simpa [add_comm g] using layer_mul hc ha
  have hr : (c*A).degree < d := hx.1.trans_lt (WithBot.coe_lt_coe.mpr hl)
  rw [low_quotient (Q := 0) hh hr (by simp) hn]
  simp only [layer,hx.1,hx.2,neg_zero,Nat.cast_inj, and_true]
  exact and_congr_right fun _ => eq_comm

/-- A shift belongs to the formal infinity-place window if its leading terms cancel. -/
def window (m n g : ℕ) (c H : K[X]) : Prop :=
  (X^n - c*X^m - H).degree < ↑(max n (m+g))

theorem in_window (hc : layer g 1 c) (ha : layer m 1 A) (hb : layer n 1 B)
    (he : B = c*A + h*W) : window m n g c (h*W) := by
  have hB := layer_diff (layer_pow n) hb
  have hA := layer_diff ha (layer_pow m)
  have hC : (c*(A-X^m)).degree < ↑(m+g) := by
    rw [degree_mul,hc.1,add_comm m, Nat.cast_add]
    exact WithBot.add_lt_add_left (by simp) hA
  unfold window
  rw [show X^n - c*X^m - h*W = X^n - B + c*(A-X^m) by rw [he]; ring]
  exact (degree_add_le _ _).trans_lt (max_lt
    (hB.trans_le (WithBot.coe_le_coe.mpr (le_max_left _ _)))
    (hC.trans_le (WithBot.coe_le_coe.mpr (le_max_right _ _))))

theorem exact_window (hc : layer g 1 c) (hgn : g ≤ n) :
    window m n g c (h*W) ↔ ∃ A B, layer m (1 : K) A ∧ layer n 1 B ∧ B = c*A + h*W := by
  refine ⟨fun hw => ?_, fun ⟨_,_,ha,hb,he⟩ => in_window hc ha hb he⟩
  let D := X^n - c*X^m - h*W
  by_cases hmn : m+g ≤ n
  · have hd : D.degree < n := by simpa [window,D,max_eq_left hmn] using hw
    refine ⟨X^m,X^n + -D, layer_pow _, layer_shift (layer_pow n) ?_, ?_⟩
    · simpa
    · unfold D; ring
  have hd : D.degree < ↑(m+g) := by
    simpa [window,D,max_eq_right (Nat.le_of_not_ge hmn)] using hw
  have hr := degree_modByMonic_lt D (show c.Monic from hc.2)
  rw [hc.1] at hr
  have he := modByMonic_add_div D c
  have hq : (D /ₘ c).degree < m := by
    by_cases hq : D /ₘ c = 0
    · simp [hq]
    have hg : (c * (D /ₘ c)).degree < ↑(m+g) := by
      rw [show c * (D /ₘ c) = D - D %ₘ c by linear_combination he]
      exact (degree_sub_le _ _).trans_lt (max_lt hd (hr.trans_le
        (WithBot.coe_le_coe.mpr (Nat.le_add_left _ _))))
    have hq' := ((small_factor hc hq).mp hg).2
    simpa using hq'
  refine ⟨X^m + D /ₘ c, X^n + -(D %ₘ c), layer_shift (layer_pow m) hq,
    layer_shift (layer_pow n) ?_, ?_⟩
  · rw [degree_neg]
    exact hr.trans_le (WithBot.coe_le_coe.mpr hgn)
  · unfold D at *
    linear_combination -he

theorem window_high (hh : layer d 1 h) (hc : layer g 1 c) (hm : m+g < n) :
    window m n g c (h*W) ↔ d ≤ n ∧ layer (n-d) 1 W := by
  have hsm : layer (m+g) 1 (c*X^m) := by
    simpa [add_comm g] using layer_mul hc (layer_pow m)
  have hsub : (- (c*X^m)).degree < ↑n := by
    rw [degree_neg,hsm.1]; exact Nat.cast_lt.mpr hm
  have hy := layer_shift (layer_pow n) hsub
  rw [← sub_eq_add_neg] at hy
  unfold window
  rw [max_eq_left hm.le, ← degree_neg, neg_sub, ← layer_iff_diff hy, factor_layer hh]

theorem window_low (hh : layer d 1 h) (hc : layer g 1 c) (hm : n < m+g) :
    window m n g c (h*W) ↔ d ≤ m+g ∧ layer (m+g-d) (-1) W := by
  have hsm : layer (m+g) (-1) (-(c*X^m)) := by
    have hp := layer_mul hc (layer_pow m)
    simp only [layer,degree_neg,leadingCoeff_neg,hp.1,hp.2,add_comm g,one_mul,and_self]
  have hsub : (X^n : K[X]).degree < ↑(m+g) := by
    rw [degree_X_pow]; exact Nat.cast_lt.mpr hm
  have hy := layer_shift hsm hsub
  rw [add_comm (-_), ← sub_eq_add_neg] at hy
  unfold window
  rw [max_eq_right hm.le, ← degree_neg, neg_sub, ← layer_iff_diff hy, factor_layer hh]

theorem window_equal (hh : layer d 1 h) (hc : layer g 1 c) (hw : W ≠ 0) :
    window m (m+g) g c (h*W) ↔ d ≤ m+g ∧ W.degree < ↑(m+g-d) := by
  have hsm : layer (m+g) 1 (c*X^m) := by simpa [add_comm g] using layer_mul hc (layer_pow m)
  have hd := layer_diff (layer_pow _) hsm
  unfold window
  rw [max_self, ← small_factor hh hw]
  constructor
  · intro hdiff
    simpa only [sub_sub_cancel] using (degree_sub_le _ _).trans_lt (max_lt hd hdiff)
  · intro hsmall
    exact (degree_sub_le _ _).trans_lt (max_lt hd hsmall)

theorem constant_nontrivial (hh : layer d 1 h) {a : K} (ha : a ≠ 1) :
    window n n 0 (C a) (h*W) ↔ d ≤ n ∧ layer (n-d) (1-a) W := by
  have hn : 1-a ≠ 0 := sub_ne_zero.mpr ha.symm
  have hc : layer n (1-a) (X^n - C a * X^n) := by
    rw [show X^n - C a * X^n = C (1-a)*X^n by simp [sub_mul]]
    simp only [layer,degree_mul,degree_C hn,zero_add,degree_X_pow,leadingCoeff_mul,
      leadingCoeff_C,leadingCoeff_X_pow,mul_one,and_self]
  unfold window
  rw [add_zero,max_self, ← degree_neg, neg_sub, ← layer_iff_diff hc, factor_layer hh]

theorem constant_scalar {b : K} (hb : b ≠ 0) :
    layer n b W ↔ ∃ V, layer n (1:K) V ∧ W = C b * V := by
  constructor
  · intro hW
    refine ⟨C b⁻¹ * W, ?_, ?_⟩
    · simp [layer,degree_mul,degree_C (inv_ne_zero hb),hW.1,leadingCoeff_mul,hW.2,hb]
    · rw [← mul_assoc,← map_mul,mul_inv_cancel₀ hb,map_one,one_mul]
  · rintro ⟨V,hV,rfl⟩
    simp [layer,degree_mul,degree_C hb,hV.1,leadingCoeff_mul,hV.2]

/-- For n < g the infinity-place test can be strictly weaker than existence. -/
theorem small_output_obstruction :
    window 1 1 2 (X^2 : (ZMod 2)[X]) (X^3+1) ∧
      ¬ ∃ A B : (ZMod 2)[X], layer 1 1 A ∧ layer 1 1 B ∧ B = X^2*A + (X^3+1) := by
  constructor
  · unfold window
    norm_num
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [show (X - X^2 * X - (X^3 + 1) : (ZMod 2)[X]) = X - 1 by
      have hz : (2 : (ZMod 2)[X]) = 0 := by
        simpa only [map_ofNat,map_zero] using congrArg (C : ZMod 2 →+* (ZMod 2)[X]) h2
      linear_combination -(X^3)*hz]
    exact (degree_sub_le _ _).trans_lt (by simp)
  · rintro ⟨A,B,_,hb,he⟩
    have hcoef := coeff_natDegree (p := B)
    rw [(degree_eq_iff_natDegree_eq (layer_ne hb)).mp hb.1,hb.2,he] at hcoef
    rw [mul_comm (X^2),coeff_add,coeff_mul_X_pow',coeff_add,coeff_X_pow,coeff_one] at hcoef
    norm_num at hcoef

theorem constant_off_diagonal (hh : layer d 1 h) {a : K} (ha : a ≠ 0) (hne : n ≠ m) :
    window m n 0 (C a) (h*W) ↔
      d ≤ max n m ∧ ∃ V, layer (max n m - d) 1 V ∧ W = C (if m < n then 1 else -a) * V := by
  have hsm : layer m (-a) (-(C a * X^m)) := by
    simp [layer,degree_mul,degree_C ha,leadingCoeff_mul]
  unfold window
  rw [add_zero]
  rcases lt_or_gt_of_ne hne with hn|hn
  · have hsub : (X^n : K[X]).degree < ↑m := by rw [degree_X_pow]; exact Nat.cast_lt.mpr hn
    have hy := layer_shift hsm hsub
    rw [add_comm (-_),← sub_eq_add_neg] at hy
    rw [max_eq_right hn.le,← degree_neg,neg_sub,← layer_iff_diff hy,factor_layer hh,
      constant_scalar (neg_ne_zero.mpr ha),ite_eq_right (not_lt.mpr hn.le)]
  · have hy := layer_shift (layer_pow n) (hsm.1.trans_lt (Nat.cast_lt.mpr hn))
    rw [← sub_eq_add_neg] at hy
    rw [max_eq_left hn.le,← degree_neg,neg_sub,← layer_iff_diff hy,factor_layer hh,
      constant_scalar (one_ne_zero (α := K)),ite_eq_left hn]

theorem constant_quotients (hh : layer d 1 h) {a : K} (ha : a ≠ 1) (hw : W ≠ 0) :
    (window n n 0 (C a) (h*W) ↔
       d ≤ n ∧ ∃ V, layer (n-d) 1 V ∧ W = C (1-a)*V) ∧
    (window n n 0 1 (h*W) ↔ d ≤ n ∧ W.degree < ↑(n-d)) := by
  constructor
  · rw [constant_nontrivial hh ha,constant_scalar (sub_ne_zero.mpr ha.symm)]
  · have hu : layer 0 1 (1:K[X]) := by simp [layer]
    simpa only [add_zero] using window_equal (m := n) (g := 0) hh hu hw

theorem nontrivial_slope [Fintype K] (h : 2 < Fintype.card K) :
    ∃ a : K, a ≠ 0 ∧ a ≠ 1 := by
  classical
  obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card (s := {0,1}) (t := (univ : Finset K))
    (by rw [card_pair zero_ne_one,card_univ]; exact h)
  exact ⟨a, by simpa using ha⟩

end Counting
end AffineShiftedStrip
