import PoissonMaster.SchurContinuous
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory Set
namespace PoissonMaster.Schur

def average (r : ℝ) (V : ℝ → ℝ) := (∫ t in -r..r, V t) / (2*r)

def variance (r : ℝ) (V : ℝ → ℝ) := average r (fun t => (V t - average r V)^2)

def crossWeight (r : ℝ) (w : ℝ → ℝ) (t : ℝ) :=
  ((∫ x in 0..(r+t)/2, w x) + (∫ x in 0..(r-t)/2, w x))/2

structure EvenLipschitz (r L : ℝ) (V : ℝ → ℝ) : Prop where
  nonneg : 0 ≤ L
  even : ∀ x ∈ Icc (-r) r, V (-x) = V x
  lip : ∀ x ∈ Icc (-r) r, ∀ y ∈ Icc (-r) r, |V x - V y| ≤ L * |x-y|

theorem EvenLipschitz.cont {r L : ℝ} {V : ℝ → ℝ} (h : EvenLipschitz r L V) :
    ContinuousOn V (Icc (-r) r) := by
  apply LipschitzOnWith.continuousOn (K := ⟨L,h.nonneg⟩)
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [Real.dist_eq, Real.dist_eq]
  exact h.lip x hx y hy

theorem primitive_slope {w : ℝ → ℝ} {r d : ℝ} (hw : IntervalIntegrable w volume 0 r)
    (hb : ∀ x ∈ Icc 0 r, 0 ≤ w x ∧ w x ≤ d)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ r) :
    0 ≤ (∫ x in 0..v, w x)-(∫ x in 0..u, w x) ∧
    (∫ x in 0..v, w x)-(∫ x in 0..u, w x) ≤ (v-u)*d := by
  have hr := (hu.trans huv).trans hv
  have hi : IntervalIntegrable w volume 0 u :=
    hw.mono_set (by rw [uIcc_of_le hu, uIcc_of_le hr]; exact Icc_subset_Icc le_rfl (huv.trans hv))
  have hj : IntervalIntegrable w volume u v :=
    hw.mono_set (by rw [uIcc_of_le huv, uIcc_of_le hr]; exact Icc_subset_Icc hu hv)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi hj, add_sub_cancel_left]
  refine ⟨intervalIntegral.integral_nonneg huv fun t ht =>
    (hb t ⟨hu.trans ht.1,ht.2.trans hv⟩).1, ?_⟩
  have hs := intervalIntegral.integral_mono_on (g := fun _ => d) huv hj intervalIntegrable_const
    (fun t ht => (hb t ⟨hu.trans ht.1,ht.2.trans hv⟩).2)
  rwa [intervalIntegral.integral_const, smul_eq_mul] at hs

theorem cross_lip {w : ℝ → ℝ} {r d : ℝ} (hd : 0 ≤ d) (hw : IntervalIntegrable w volume 0 r)
    (hb : ∀ x ∈ Icc 0 r, 0 ≤ w x ∧ w x ≤ d) :
    EvenLipschitz r (d/4) (crossWeight r w) := by
  have hstep (u v : ℝ) (hu : -r ≤ u) (huv : u ≤ v) (hv : v ≤ r) :
      |crossWeight r w u - crossWeight r w v| ≤ d/4 * |u-v| := by
    obtain ⟨h₁,h₂⟩ := primitive_slope hw hb (u := (r+u)/2) (v := (r+v)/2)
      (by linarith) (by linarith) (by linarith)
    obtain ⟨h₃,h₄⟩ := primitive_slope hw hb (u := (r-v)/2) (v := (r-u)/2)
      (by linarith) (by linarith) (by linarith)
    rw [abs_of_nonpos (sub_nonpos.mpr huv), abs_le]
    unfold crossWeight
    constructor <;> linarith only [h₁,h₂,h₃,h₄]
  refine ⟨by positivity, ?_, ?_⟩
  · intro x _
    unfold crossWeight
    rw [sub_neg_eq_add, ← sub_eq_add_neg, add_comm (∫ x in 0..(r-x)/2, w x)]
  · intro x hx y hy
    rcases le_total x y with h|h
    · exact hstep x y hx.1 h hy.2
    · rw [abs_sub_comm, abs_sub_comm x]
      exact hstep y x hy.1 h hx.2

theorem folded_moment {r : ℝ} (hr : 0 < r) :
    (∫ t in -r..r, (|t|-r/2)^2) = 2*r * (r^2/12) := by
  let f : ℝ → ℝ := fun t => (|t|-r/2)^2
  have hc : Continuous f := by unfold f; fun_prop
  have he : (∫ t in -r..0, f t) = ∫ t in 0..r, f t := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := r) f
    simp only [f, abs_neg, neg_zero] at h
    exact h.symm
  have hi : (∫ t in 0..r, f t) = r^3/12 := by
    have hid : IntervalIntegrable (fun t : ℝ => t) volume 0 r := continuous_id.intervalIntegrable _ _
    have hsq : IntervalIntegrable (fun t : ℝ => t^2) volume 0 r :=
      (continuous_id.pow 2).intervalIntegrable _ _
    have hh : (∫ t in 0..r, f t) = ∫ t in 0..r, t^2 - r*t + r^2/4 := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hr.le]
      intro t ht
      unfold f
      rw [abs_of_nonneg ht.1]; ring
    rw [hh, intervalIntegral.integral_add (hsq.sub (hid.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub hsq (hid.const_mul _), integral_pow,
      intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
    ring
  change (∫ t in -r..r, f t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable (-r) 0) (hc.intervalIntegrable 0 r), he, hi]
  ring

theorem central_sq {r L : ℝ} {V : ℝ → ℝ} (hr : 0 < r) (h : EvenLipschitz r L V)
    (c : ℝ) : (∫ t in -r..r, (V t - c)^2) =
      (∫ t in -r..r, (V t - average r V)^2) + 2*r*(average r V-c)^2 := by
  have hrr : -r ≤ r := by linarith
  have hi := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hrr h.cont
  have hs : IntervalIntegrable (fun t => (V t-average r V)^2) volume (-r) r :=
    ContinuousOn.intervalIntegrable_of_Icc hrr (by have := h.cont; fun_prop)
  have hh : (∫ t in -r..r, (V t - c)^2) =
      ∫ t in -r..r, (V t-average r V)^2 +
        2*(average r V-c)*(V t-average r V)+(average r V-c)^2 := by
    apply intervalIntegral.integral_congr
    intro t _
    ring
  have he : (∫ t in -r..r, V t) = 2*r*average r V := by
    unfold average
    field_simp
  rw [hh, intervalIntegral.integral_add
      (hs.add ((hi.sub intervalIntegrable_const).const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_add hs ((hi.sub intervalIntegrable_const).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi intervalIntegrable_const,
    he, intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
  ring

/-- The comparison with the single value at the midpoint of the folded interval
gives the sharp constant for all even Lipschitz functions. -/
theorem variance_bound {r L : ℝ} {V : ℝ → ℝ} (hr : 0 < r) (h : EvenLipschitz r L V) :
    variance r V ≤ L^2*r^2/12 := by
  have hrr : -r ≤ r := by linarith
  have ha : IntervalIntegrable (fun t => (V t - V (r/2))^2) volume (-r) r :=
    ContinuousOn.intervalIntegrable_of_Icc hrr (by have := h.cont; fun_prop)
  have hb : IntervalIntegrable (fun t => L^2 * (|t|-r/2)^2) volume (-r) r :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hx (t : ℝ) (ht : t ∈ Icc (-r) r) :
      (V t-V (r/2))^2 ≤ L^2*(|t|-r/2)^2 := by
    have he : V |t| = V t := by
      rcases le_total 0 t with ht'|ht'
      · rw [abs_of_nonneg ht']
      · rw [abs_of_nonpos ht', h.even _ ht]
    have h₁ := h.lip |t| ⟨by linarith [abs_nonneg t],abs_le.mpr ht⟩ (r/2)
      ⟨by linarith,by linarith⟩
    rw [he] at h₁
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
    rwa [mul_pow, sq_abs, sq_abs] at h₂
  have hi := intervalIntegral.integral_mono_on hrr ha hb hx
  rw [central_sq hr h, intervalIntegral.integral_const_mul, folded_moment hr] at hi
  unfold variance
  refine (div_le_iff₀ (by positivity : 0 < 2*r)).mpr ?_
  linarith only [hi,mul_nonneg hr.le (sq_nonneg (average r V-V (r/2)))]

theorem cross_variance {w : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hw : IntervalIntegrable w volume 0 r)
    (hb : ∀ x ∈ Icc 0 r, 0 ≤ w x ∧ w x ≤ 47/100) :
    variance r (crossWeight r w) ≤ (47/100)^2*r^2/192 := by
  apply (variance_bound hr (cross_lip (by norm_num) hw hb)).trans
  exact le_of_eq (by ring)
end PoissonMaster.Schur
