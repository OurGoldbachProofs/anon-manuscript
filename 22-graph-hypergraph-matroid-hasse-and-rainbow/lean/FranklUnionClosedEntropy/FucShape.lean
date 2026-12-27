import FranklUnionClosedEntropy.FucCouplingWalls

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true
set_option maxHeartbeats 850000

namespace FranklUnionClosedEntropy

def FallsOnce (g : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ x y : ℝ, a < x → x < y → y < 1 → g x < 0 → 0 < g y → False

theorem sign_from_derivative {f g : ℝ → ℝ} {a : ℝ} (h : 0 ≤ f a)
    (hd : ∀ x, a ≤ x → x < 1 → HasDerivAt f (g x) x)
    (hg : FallsOnce g a) : FallsOnce f a := by
  intro x y ax xy y1 hx hy
  obtain ⟨u,hu,du⟩ := exists_hasDerivAt_eq_slope f g ax
    (fun z hz => (hd z hz.1 (hz.2.trans_lt (xy.trans y1))).continuousAt.continuousWithinAt)
    (fun z hz => hd z hz.1.le (hz.2.trans (xy.trans y1)))
  obtain ⟨v,hv,dv⟩ := exists_hasDerivAt_eq_slope f g xy
    (fun z hz => (hd z (ax.le.trans hz.1) (hz.2.trans_lt y1)).continuousAt.continuousWithinAt)
    (fun z hz => hd z (ax.trans hz.1).le (hz.2.trans y1))
  refine hg u v hu.1 (hu.2.trans hv.1) (hv.2.trans y1) ?_ ?_
  · rw [du]
    exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  · rw [dv]
    exact div_pos (by linarith) (by linarith)

theorem endpoint_min {f g : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ f a) (hb : 0 ≤ f 1)
    (hc : ContinuousOn f (Set.Icc a 1))
    (hd : ∀ x, a < x → x < 1 → HasDerivAt f (g x) x)
    (hg : FallsOnce g a) {x : ℝ} (ax : a ≤ x) (x1 : x ≤ 1) : 0 ≤ f x := by
  rcases ax.eq_or_lt with he|hax
  · rwa [← he]
  rcases x1.eq_or_lt with he|hx1
  · rwa [he]
  by_contra! hx
  obtain ⟨u,hu,du⟩ := exists_hasDerivAt_eq_slope f g hax
    (hc.mono (fun _ hz => ⟨hz.1,hz.2.trans x1⟩))
    (fun z hz => hd z hz.1 (hz.2.trans hx1))
  obtain ⟨v,hv,dv⟩ := exists_hasDerivAt_eq_slope f g hx1
    (hc.mono (fun _ hz => ⟨ax.trans hz.1,hz.2⟩))
    (fun z hz => hd z (hax.trans hz.1) hz.2)
  refine hg u v hu.1 (hu.2.trans hv.1) hv.2 ?_ ?_
  · rw [du]
    exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  · rw [dv]
    exact div_pos (by linarith) (by linarith)

noncomputable def golden : ℝ := 1 - critical

lemma golden_sq : golden ^ 2 = 1 - golden := by
  simp only [golden, critical_eq, sub_sub_cancel]

lemma golden_bounds : 618 / 1000 < golden ∧ golden < 619 / 1000 := by
  unfold golden
  constructor <;> linarith [critical_bounds.1,critical_bounds.2]

noncomputable def slopeNum (x : ℝ) : ℝ :=
  (2 * golden - x) * Real.log (1 - x) + 2 * golden * Real.log (1 + x)

noncomputable def slopeFirst (x : ℝ) : ℝ :=
  -Real.log (1 - x) - (2 * golden - x) / (1 - x) + 2 * golden / (1 + x)

noncomputable def slopeSecond (x : ℝ) : ℝ :=
  (2 - 2 * golden - x) / (1 - x)^2 - 2 * golden / (1 + x)^2

theorem slope_zero : slopeNum golden = 0 := by
  have h₁ : 0 < golden := by linarith [golden_bounds.1]
  have h₂ : golden * (1 + golden) = 1 := by nlinarith [golden_sq]
  have hl := congrArg Real.log h₂
  rw [Real.log_mul h₁.ne' (by positivity), Real.log_one] at hl
  unfold slopeNum
  rw [← golden_sq, Real.log_pow]
  push_cast
  linear_combination 2 * golden * hl

theorem slope_initial : 0 ≤ slopeFirst golden := by
  have h₀ : 0 < golden := by linarith [golden_bounds.1]
  have h₁ : golden < 1 := by linarith [golden_bounds.2]
  have hl : (9:ℝ)/10 ≤ Real.log ((1 - golden)⁻¹) := by
    have h := log_div_ge_series6 (x := 3/7) (by norm_num) (by norm_num)
    have hu : (1 + 3/7) / (1 - 3/7) ≤ (1 - golden)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) (by linarith)]
      linarith [golden_bounds.1]
    exact le_trans (by linarith only [h]) (Real.log_le_log (by norm_num) hu)
  have ha : (2 * golden - golden) / (1 - golden) = 1 + golden := by
    rw [div_eq_iff (by linarith : 1 - golden ≠ 0)]
    nlinarith [golden_sq]
  have hb : 2 * golden / (1 + golden) = 2 * (1 - golden) := by
    rw [div_eq_iff (by linarith : 1 + golden ≠ 0)]
    nlinarith [golden_sq]
  rw [Real.log_inv] at hl
  unfold slopeFirst
  rw [ha,hb]
  linarith [golden_bounds.2]

lemma slope_deriv (x : ℝ) (hx : 0 ≤ x) (hx' : x < 1) :
    HasDerivAt slopeNum (slopeFirst x) x := by
  have ha := (hasDerivAt_id' x).const_sub (2 * golden)
  have hb := ((hasDerivAt_id' x).const_sub 1).log (by linarith)
  have hc := ((hasDerivAt_id' x).const_add 1).log (by linarith)
  convert (ha.mul hb).add (hc.const_mul (2 * golden)) using 1
  · rfl
  unfold slopeFirst
  ring

lemma slope_first_deriv (x : ℝ) (hx : 0 ≤ x) (hx' : x < 1) :
    HasDerivAt slopeFirst (slopeSecond x) x := by
  have ha := (hasDerivAt_id' x).const_sub (2 * golden)
  have hb := (hasDerivAt_id' x).const_sub 1
  have hc := (hasDerivAt_id' x).const_add 1
  have hu := (hb.log (by linarith)).neg
  have hv := ha.div hb (by linarith)
  have hw := (hasDerivAt_const x (2 * golden)).div hc (by linarith)
  convert (hu.sub hv).add hw using 1
  · rfl
  unfold slopeSecond
  field_simp [show 1-x ≠ 0 by linarith, show 1+x ≠ 0 by linarith]
  ring

lemma slope_second_deriv (x : ℝ) (hx : 0 ≤ x) (hx' : x < 1) :
    HasDerivAt slopeSecond
      ((3 - 4 * golden - x) / (1 - x)^3 + 4 * golden / (1 + x)^3) x := by
  have ha := (hasDerivAt_id' x).const_sub (2 - 2 * golden)
  have hb := ((hasDerivAt_id' x).const_sub 1).pow 2
  have hc := ((hasDerivAt_id' x).const_add 1).pow 2
  have hv := ha.div hb (by exact pow_ne_zero _ (by linarith))
  have hw := (hasDerivAt_const x (2 * golden)).div hc (by exact pow_ne_zero _ (by linarith))
  convert hv.sub hw using 1
  · rfl
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp [show 1-x ≠ 0 by linarith, show 1+x ≠ 0 by linarith]
  ring

theorem slope_second_sign : FallsOnce slopeSecond golden := by
  intro x y hx hxy hy hn hp
  have hmono : AntitoneOn slopeSecond (Set.Ico golden 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ico _ _)
    · exact fun z hz => (slope_second_deriv z (by linarith [hz.1,golden_bounds.1]) hz.2).continuousAt.continuousWithinAt
    · intro z hz
      have h : z ∈ Set.Ico golden 1 := interior_subset hz
      exact (slope_second_deriv z (by linarith [h.1,golden_bounds.1]) h.2).differentiableAt.differentiableWithinAt
    · intro z hz
      have h : z ∈ Set.Ico golden 1 := interior_subset hz
      rw [(slope_second_deriv z (by linarith [h.1,golden_bounds.1]) h.2).deriv]
      have h1 : 0 < 1 - z := sub_pos.mpr h.2
      have h2 : 0 < 1 + z := by linarith [h.1,golden_bounds.1]
      have h3 : 0 < 4 * golden + z - 3 := by linarith [h.1,golden_bounds.1]
      suffices 4 * golden / (1 + z)^3 ≤ -((3 - 4 * golden - z) / (1 - z)^3) by linarith
      rw [← neg_div, show -(3 - 4 * golden - z) = 4 * golden + z - 3 by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      calc 4 * golden * (1 - z) ^ 3 ≤ 4 * (619 / 1000 : ℝ) * (382 / 1000) ^ 3 := by
              gcongr <;> linarith [h.1,golden_bounds.1,golden_bounds.2]
           _ ≤ (90 / 1000 : ℝ) * (1618 / 1000) ^ 3 := by norm_num
           _ ≤ (4 * golden + z - 3) * (1 + z) ^ 3 := by
              gcongr <;> linarith [h.1,golden_bounds.1]
  exact (hmono ⟨hx.le,hxy.trans hy⟩ ⟨(hx.trans hxy).le,hy⟩ hxy.le).not_gt (hn.trans hp)

theorem slope_sign : FallsOnce slopeNum golden :=
  sign_from_derivative slope_zero.ge (fun x hx => slope_deriv x (by linarith [golden_bounds.1]))
    (sign_from_derivative slope_initial (fun x hx => slope_first_deriv x (by linarith [golden_bounds.1])) slope_second_sign)

end FranklUnionClosedEntropy
