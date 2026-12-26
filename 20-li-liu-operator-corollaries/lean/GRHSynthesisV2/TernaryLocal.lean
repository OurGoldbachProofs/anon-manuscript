module

public import GRHSynthesisV2.TernaryChart

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHSynthesisV2.Ternary
noncomputable section
open Complex Metric Set GRHPillars GRHPillars.Sharp GRHPillars.Contour
open scoped Topology
set_option maxHeartbeats 1600000


open MeasureTheory
variable {a t X : ℝ} {ρ : ℂ}

def major (X a : ℝ) (ρ : ℂ) (t : ℝ) :=
  if ‖ρ‖ ≤ 505/1000 then (13/8) / ‖Osc.point (gap X) t - draw a ρ‖ else 43

lemma pole_dist (hx : 8 ≤ X) (hr : (draw a ρ).re = 1/2) (t : ℝ) :
    0 < ‖Osc.point (gap X) t - draw a ρ‖ := by
  refine lt_of_lt_of_le ?_ (re_le_norm _)
  simp [Osc.point,hr,gap_pos hx]

lemma major_cont (hx : 8 ≤ X) (hr : (draw a ρ).re = 1/2) :
    Continuous (major X a ρ) := by
  unfold major
  split_ifs
  · exact continuous_const.div (by unfold Osc.point; fun_prop)
      (fun t => (pole_dist hx hr t).ne')
  exact continuous_const

lemma major_sq (hx : 8 ≤ X) (hL : 61 ≤ L X) (hr : (draw a ρ).re = 1/2) :
    (∫ t in Icc (a-1/2) (a+1/2), (major X a ρ t)^2) ≤ 34 * L X := by
  by_cases h : ‖ρ‖ ≤ 505/1000
  · have he (t : ℝ) : (major X a ρ t)^2 =
        ((13/8)^2 * (4 * L X)) * Osc.poisson (gap X) (draw a ρ).im t := by
      rw [major,ite_eq_left h,div_pow,Complex.sq_norm,normSq_apply]
      simp only [Osc.point,sub_re,sub_im,add_re,add_im,mul_I_re,mul_I_im,ofReal_re,ofReal_im,
        neg_zero,add_zero,zero_add,hr,Osc.poisson]
      rw [show 1/2+gap X-1/2 = gap X by ring]
      have hp : 0 < L X := by linarith
      unfold gap
      field_simp
    simp_rw [he,integral_const_mul]
    have hp : 0 < L X := by linarith
    refine (mul_le_mul_of_nonneg_left (Osc.poisson_integral (gap_pos hx)
      (by linarith : a-1/2 ≤ a+1/2) (draw a ρ).im) (by positivity)).trans ?_
    linarith only [hL,mul_le_mul_of_nonneg_right Real.pi_lt_d2.le hp.le]
  simp only [major,ite_eq_right h,setIntegral_const,Real.volume_real_Icc,smul_eq_mul,
    max_eq_left (by linarith : 0 ≤ a+1/2-(a-1/2))]
  linarith


lemma transport (hx : 8 ≤ X) (ht : |t-a| ≤ 1/2) (hp : 0 < ‖ρ‖)
    (hu : ‖ρ‖ ≤ 9/10) (hr : (draw a ρ).re = 1/2) :
    let s := Osc.point (gap X) t
    jac a s * cost ‖ρ‖ ‖coord a s-ρ‖ ≤ charge ‖ρ‖ * major X a ρ t := by
  intro s
  obtain ⟨h,hz⟩ := coord_bound ht (gap_pos hx) (gap_eighth hx)
  have h₁ : 0 < ‖s-center a+2‖ := by unfold s; linarith
  have hj : 0 ≤ jac a s := by unfold jac k; positivity
  have hn : 0 < ‖coord a s - ρ‖ := by
    apply norm_pos_iff.mpr
    intro he
    have he' := (draw_coord a (norm_pos_iff.mp h₁)).2
    rw [sub_eq_zero.mp he] at he'
    exact (pole_dist hx hr t).ne' (by change ‖s - draw a ρ‖ = 0; rw [he',sub_self,norm_zero])
  have hc : 0 ≤ charge ‖ρ‖ := neg_nonneg.mpr (Real.log_nonpos hp.le (by linarith))
  rw [major]
  split
  · next hb =>
    have hd := derivative_dist h hb hr
    have hv := pole_dist hx hr t
    refine (mul_le_mul_of_nonneg_left (cost_near hp hb hn) hj).trans ?_
    change _ ≤ _ * (_ / ‖s - draw a ρ‖)
    change 0 < ‖s - draw a ρ‖ at hv
    change jac a s * ‖s - draw a ρ‖ ≤ 109/100 * ‖coord a s - ρ‖ at hd
    rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ hn hv]
    linarith only [mul_le_mul_of_nonneg_left hd hc,mul_nonneg hc hn.le]
  · next hb =>
    have hl : ‖ρ‖-467/1000 ≤ ‖coord a s-ρ‖ := by
      rw [norm_sub_rev]
      exact le_trans (sub_le_sub_left hz _) (norm_sub_norm_le _ _)
    exact (mul_le_mul_of_nonneg_left (cost_far (le_of_not_ge hb) hu hl) hj).trans
      ((mul_le_of_le_one_left (by positivity) (jac_le h)).trans_eq (mul_comm _ _))


open Finset in
lemma weighted {Z : Finset ℂ} {w : ℂ → ℝ} {M y : ℝ} (v : ℂ → ℝ)
    (hp : 0 < M) (hw : ∀ i ∈ Z, 0 ≤ w i) (hZ : ∑ i ∈ Z, w i ≤ M) (hy : 0 ≤ y)
    (hb : y ≤ 6 + 30 * (M-∑ i ∈ Z, w i) + ∑ i ∈ Z, w i * v i) :
    y^2 ≤ 1836 + 51/50 * M * (30^2*(M-∑ i ∈ Z, w i) + ∑ i ∈ Z, w i * v i ^ 2) := by
  let U := M-∑ i ∈ Z, w i
  let Y := 30 * U + ∑ i ∈ Z, w i * v i
  have ha := sum_nonneg (s := Z) fun i hi => mul_nonneg (hw i hi) (sq_nonneg (M*v i-Y))
  have he (i : ℂ) : w i * (M*v i-Y)^2 =
      M^2 * (w i*v i^2) - 2*M*Y*(w i*v i) + w i*Y^2 := by ring
  simp_rw [he,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul] at ha
  have hc : Y^2 ≤ M * (30^2*U + ∑ i ∈ Z, w i * v i ^ 2) := by
    apply le_of_mul_le_mul_left _ hp
    have h1 : ∑ i ∈ Z, w i * v i = Y - 30*U := by unfold Y; ring
    have h2 : ∑ i ∈ Z, w i = M - U := by unfold U; ring
    rw [h1,h2] at ha
    linarith only [ha,mul_nonneg (show 0 ≤ U from sub_nonneg.mpr hZ) (sq_nonneg (30*M-Y))]
  refine (pow_le_pow_left₀ hy (show y ≤ 6 + Y by unfold Y U; linarith only [hb]) 2).trans ?_
  change _ ≤ 1836 + 51/50 * M * (30^2*U + ∑ i ∈ Z, w i * v i ^ 2)
  linarith only [hc,sq_nonneg (Y-300)]


lemma average_sq {Z : Finset ℂ} {w : ℂ → ℝ} {M : ℝ} {b : ℝ → ℂ}
    (hx : 8 ≤ X) (hL : 61 ≤ L X) (hm : 14 ≤ M) (hr : ∀ i ∈ Z, (draw a i).re = 1/2)
    (hw : ∀ i ∈ Z, 0 ≤ w i) (hZ : ∑ i ∈ Z, w i ≤ M) (hb : Continuous b)
    (he : ∀ t : ℝ, |t-a| ≤ 1/2 → ‖b t‖ ≤ 6 + 30 * (M-∑ i ∈ Z, w i) +
      ∑ i ∈ Z, w i * major X a i t) :
    (∫ t in Icc (a-1/2) (a+1/2), ‖b t‖^2) ≤ 35 * L X * M^2 := by
  let J := Icc (a-1/2) (a+1/2)
  let U := M-∑ i ∈ Z, w i
  let f := fun i t => w i * major X a i t ^ 2
  have hp : 0 < M := by linarith
  have hc (i) (hi : i ∈ Z) : Continuous (f i) :=
    (major_cont hx (hr i hi) |>.pow 2).const_mul _
  have hi (i) (h : i ∈ Z) : IntegrableOn (f i) J := (hc i h).integrableOn_Icc
  have hv : volume.real J = 1 := by
    rw [show J = _ from rfl,Real.volume_real_Icc,max_eq_left (by linarith)]
    ring
  have hcs : Continuous (fun t => ∑ i ∈ Z, f i t) := continuous_finsetSum Z hc
  have hv' : IntegrableOn (fun t => 30^2*U + ∑ i ∈ Z, f i t) J :=
    (continuous_const.add hcs).integrableOn_Icc
  refine le_trans (b := ∫ t in J, 1836 + 51/50*M*(30^2*U + ∑ i ∈ Z, f i t)) ?_ ?_
  · apply setIntegral_mono_on (hb.norm.pow 2).integrableOn_Icc
      ((continuous_const.add ((continuous_const.add hcs).const_mul _)).integrableOn_Icc)
      measurableSet_Icc
    exact fun t ht => weighted (fun i => major X a i t) hp hw hZ (norm_nonneg _)
      (he t (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩))
  have h0 (c : ℝ) : IntegrableOn (fun _ : ℝ => c) J := continuous_const.integrableOn_Icc
  rw [integral_add (h0 _) (Integrable.const_mul hv' _),integral_const_mul,
    integral_add (h0 _) hcs.integrableOn_Icc,integral_finsetSum Z hi]
  simp only [setIntegral_const,hv,smul_eq_mul,one_mul]
  have hsum : (∑ i ∈ Z, ∫ t in J, f i t) ≤ (M-U) * (34 * L X) := by
    rw [show M-U = ∑ i ∈ Z, w i by unfold U; ring,Finset.sum_mul]
    refine Finset.sum_le_sum fun i h => ?_
    rw [show f i = _ from rfl,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (major_sq hx hL (hr i h)) (hw i h)
  have h1 : 61*14^2 ≤ L X * M^2 :=
    mul_le_mul hL (pow_le_pow_left₀ (by norm_num) hm 2) (by positivity) (by linarith)
  linarith only [h1,mul_le_mul_of_nonneg_left hsum hp.le,
    mul_le_mul_of_nonneg_right hL (show 0 ≤ M*U from mul_nonneg hp.le (sub_nonneg.mpr hZ)),
    show 0 ≤ M*U from mul_nonneg hp.le (sub_nonneg.mpr hZ)]


/-- A full power of the logarithm is saved by integrating the square of
each reflected pole with its Jensen weight before summing. -/
theorem local_mean (hg : PrimitiveGRH) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {X : ℝ} (hx : 8 ≤ X) (hL : 61 ≤ L X) (a : ℝ) :
    (∫ t in Icc (a-1/2) (a+1/2), ‖B χ X t‖^2) ≤
      35 * L X * Real.log (2^22 * (q:ℝ) * (2+|a|))^2 := by
  have hcap : 2 ≤ cap q a := (by norm_num : (2:ℝ) ≤ 2^22).trans (cap_min a q)
  obtain ⟨Z,m,hzero,hW,hb⟩ := budget (pulled_analytic χ a) (pulled_zero χ a) hcap
    (pulled_le χ a)
  let M := Real.log (cap q a)
  let w := fun i => (m i:ℝ) * charge ‖i‖
  have hm : 14 ≤ M := by
    refine le_trans ?_ (Real.log_le_log (by positivity) (cap_min a q))
    rw [Real.log_pow]
    push_cast
    linarith only [Real.log_two_gt_d9]
  have hr (i) (hi : i ∈ Z) : (draw a i).re = 1/2 := by
    obtain ⟨hf,_,hu⟩ := hzero i hi
    have hz : ‖i‖ ≤ 1 := by linarith
    apply regularizedL_zero_line χ (all_of_primitive hg)
      (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/40) (draw_re a hz))
    by_contra h
    exact (div_ne_zero (mul_ne_zero (pow_ne_zero 2 (den_ne hz)) h)
      (norm_pos_iff.mp (by linarith [(anchor_size χ a).1]))) hf
  have hw (i) (hi : i ∈ Z) : 0 ≤ w i :=
    mul_nonneg (by positivity) (neg_nonneg.mpr (Real.log_nonpos (hzero i hi).2.1.le
      ((hzero i hi).2.2.trans (by norm_num))))
  refine average_sq hx hL hm hr hw hW (cont_B hg χ hx) ?_
  intro t ht
  let s := Osc.point (gap X) t
  have hs : s.re = 1/2 + gap X := by simp [s,Osc.point]
  have hf := regularizedL_ne χ (all_of_primitive hg) (z := s) (by rw [hs]; linarith [gap_pos hx])
  obtain ⟨h,hz⟩ := coord_bound ht (gap_pos hx) (gap_eighth hx)
  have hn : pulled χ a (coord a s) ≠ 0 := by
    have h1 : 0 < ‖s-center a+2‖ := by unfold s; linarith
    rw [pulled,(draw_coord a (norm_pos_iff.mp h1)).2]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 (den_ne (hz.trans (by norm_num)))) hf)
      (norm_pos_iff.mp (by linarith [(anchor_size χ a).1]))
  have hj : 0 ≤ jac a s := by unfold jac k; positivity
  have he := mul_le_mul_of_nonneg_left (hb _ hz hn) hj
  rw [mul_add,Finset.mul_sum] at he
  have hB := Osc.flag_bound χ (show s.re ≤ 3/4 by rw [hs]; linarith [gap_le hx])
  have hu := pull_deriv χ h hz hf
  have h1 := mul_le_of_le_one_left (mul_nonneg (by norm_num : (0:ℝ) ≤ 30) (sub_nonneg.mpr hW))
    (jac_le h)
  have h2 := Finset.sum_le_sum (s := Z) fun i hi => mul_le_mul_of_nonneg_left
    (transport hx ht (hzero i hi).2.1 (hzero i hi).2.2 (hr i hi)) (Nat.cast_nonneg (α := ℝ) (m i))
  simp only [mul_left_comm (m _ : ℝ) (jac _ _)] at h2
  change ‖-logDeriv (regularizedL χ) s + principalFlag χ / (s-1)‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg]
  change _ ≤ 6 + 30 * (Real.log (cap q a) - ∑ i ∈ Z, w i) + ∑ i ∈ Z, w i * major X a i t
  unfold w
  simp only [mul_assoc] at h2 he ⊢
  linarith only [hB,hu,he,h1,h2]

end
end GRHSynthesisV2.Ternary
