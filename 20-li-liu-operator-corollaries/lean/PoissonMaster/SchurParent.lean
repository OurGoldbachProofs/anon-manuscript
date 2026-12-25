import PoissonMaster.SchurFubini
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory Set
namespace PoissonMaster.Schur

def energy (r : ℝ) (g : ℝ → ℝ) := (∫ t in -r..r, g t ^ 2)/2

theorem cross_raw {V g : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn V (Icc (-r) r))
    (hv : variance r V ≤ (47/100)^2*r^2/192)
    (hg : IntervalIntegrable g volume (-r) r)
    (hs : IntervalIntegrable (fun t => g t ^ 2) volume (-r) r)
    (hz : (∫ t in -r..r, g t) = 0) (c : ℝ) :
    c*(∫ t in -r..r, V t * g t) ≤
      8/10000*r^2*c^2 + (9/5-47/200)*r * energy r g := by
  let B := (9/5-47/200)*r
  have hB : 0 < B := by unfold B; linarith
  have hrr : -r ≤ r := by linarith
  have hvg : IntervalIntegrable (fun t => V t * g t) volume (-r) r :=
    hg.continuousOn_mul (by rw [uIcc_of_le hrr]; exact hc)
  have hsq : IntervalIntegrable (fun t => (V t-average r V)^2) volume (-r) r :=
    ContinuousOn.intervalIntegrable_of_Icc hrr (by fun_prop)
  have hmono := intervalIntegral.integral_mono_on hrr
    ((hvg.sub (hg.const_mul (average r V))).const_mul (2*B*c))
    ((hsq.const_mul (c^2)).add (hs.const_mul (B^2))) (by
      intro t _
      linarith only [sq_nonneg (c*(V t-average r V)-B*g t)])
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hvg (hg.const_mul _),
    intervalIntegral.integral_const_mul, hz, mul_zero, sub_zero,
    intervalIntegral.integral_add (hsq.const_mul _) (hs.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  have hnum : (47/100 : ℝ)^2 < 192*(8/10000)*(9/5-47/200) := by
    have ht := (Rat.cast_lt (K := ℝ)).mpr grid.2.2.1
    push_cast at ht
    exact ht
  have hh : (∫ t in -r..r, (V t-average r V)^2) ≤ 2*B*(8/10000)*r^2 := by
    have hi := (div_le_iff₀ (by positivity : 0 < 2*r)).mp hv
    unfold B
    linarith only [hi,mul_le_mul_of_nonneg_right hnum.le (pow_nonneg hr.le 3)]
  apply le_of_mul_le_mul_left _ (show 0 < 2*B by positivity)
  change _ ≤ 2*B*(8/10000*r^2*c^2+B*energy r g)
  unfold energy
  linarith only [hmono,mul_le_mul_of_nonneg_left hh (sq_nonneg c)]

def localWeight (a : ℝ → ℝ) (s : ℝ) (x : ℝ) := q a (s+x)

theorem local_bounds {a : ℝ → ℝ} (h : Admissible a) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (localWeight a s) volume 0 (1-s) ∧
    ∀ x ∈ Icc 0 (1-s), 0 ≤ localWeight a s x ∧ localWeight a s x ≤ 47/100 := by
  obtain ⟨h₁,h₂⟩ := hs
  constructor
  · have hi : IntervalIntegrable (q a) volume s 1 :=
      (q_integrable h).mono_set (by rw [uIcc_of_le h₂,uIcc_of_le zero_le_one]; exact Icc_subset_Icc h₁ le_rfl)
    unfold localWeight
    simpa only [sub_self] using hi.comp_add_left s
  · intro x hx
    obtain ⟨h₃,h₄⟩ := hx
    exact q_bounds h _ ⟨by linarith,by linarith⟩

def parentRate (r c : ℝ) (g w : ℝ → ℝ) (x : ℝ) :=
  c^2*((r-x)*w x) + 2*c*(w x*shiftedMean r g x) +
    47/100 * shiftedMean r (fun t => g t ^ 2) x

/-- The integrated bound on the parent terms after splitting off the mean.
No continuity of the monotone penalty is used. -/
theorem parent_budget {a g : ℝ → ℝ} (h : Admissible a) {s r : ℝ}
    (hs : 0 ≤ s) (hr : 0 < r) (he : r = 1-s)
    (hg : IntervalIntegrable g volume (-r) r)
    (hsq : IntervalIntegrable (fun t => g t ^ 2) volume (-r) r)
    (hz : (∫ t in -r..r, g t) = 0) (c : ℝ) :
    IntervalIntegrable (parentRate r c g (localWeight a s)) volume 0 r ∧
    (∫ x in 0..r, parentRate r c g (localWeight a s) x) ≤
      D s * r^2*c^2 + (9/5)*r * energy r g := by
  have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hs,by linarith⟩
  let w := localWeight a s
  have hw : IntervalIntegrable w volume 0 r := by rw [he]; exact (local_bounds h hs').1
  have hb : ∀ x ∈ Icc 0 r, 0 ≤ w x ∧ w x ≤ 47/100 := by rw [he]; exact (local_bounds h hs').2
  have hc := (cross_lip (by norm_num) hw hb).cont
  have hv := cross_variance hr hw hb
  have hcross := cross_raw hr hc hv hg hsq hz c
  have hi := shift_swap hr.le hw hg
  have hj := shift_unweighted hr.le hsq
  have h₀ : IntervalIntegrable (fun x => (r-x)*w x) volume 0 r :=
    hw.continuousOn_mul (g := fun x => r-x) (by fun_prop)
  have hconst : (∫ x in 0..r, (r-x)*w x) ≤ (D s-8/10000)*r^2 := by
    have ht := intervalIntegral.integral_comp_add_left (a := 0) (b := r) (weight a) s
    rw [add_zero, show s+r = 1 by linarith] at ht
    have hf : (fun x => (r-x)*w x) = fun x => weight a (s+x) := by
      ext x
      unfold weight w localWeight
      rw [show r-x = 1-(s+x) by linarith]
    rw [hf, ht, he]
    exact integral_bound h hs'
  have hf := ((h₀.const_mul (c^2)).add (hi.1.const_mul (2*c))).add (hj.1.const_mul (47/100))
  refine ⟨hf, ?_⟩
  change (∫ x in 0..r, c^2*((r-x)*w x) + 2*c*(w x*shiftedMean r g x) +
    47/100*shiftedMean r (fun t => g t ^ 2) x) ≤ _
  rw [intervalIntegral.integral_add ((h₀.const_mul _).add (hi.1.const_mul _)) (hj.1.const_mul _),
    intervalIntegral.integral_add (h₀.const_mul _) (hi.1.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hi.2, hj.2]
  unfold energy at *
  linarith only [hcross,mul_le_mul_of_nonneg_left hconst (sq_nonneg c)]

end PoissonMaster.Schur
