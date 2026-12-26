module

/- Weighted Plancherel estimates following GRHPillars.Abel (Apache-2.0).
   The derivative of each taper is O(1/N) on the full support. -/
public import GRHDeep.BinaryTaper
public import GRHDeep.BulkProfile

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeep.Weighted
noncomputable section
open GRHPillars GRHPillars.Sharp GRHApplications MeasureTheory Set

variable {N : ℕ} {v d G D : ℝ → ℂ}

theorem error_integrable (w : ℕ → ℂ) (h : ContinuousOn G (Icc (N:ℝ) (6*N))) :
    IntegrableOn (fun x => ‖(cumul w-G) x‖^2) (Ioc (N:ℝ) (6*N)) := by
  have hi := ((cumul_int w (b := 6*(N:ℝ)) (Nat.cast_nonneg N)).sub
    (h.integrableOn_Icc (μ := volume))).mono_set Ioc_subset_Icc_self
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h
  let M := ∑ n ∈ Finset.Icc 0 (6*N), ‖w n‖
  have hk : IntegrableOn (fun _ => (M+C)^2) (Ioc (N:ℝ) (6*N)) :=
    integrableOn_const (by simp)
  apply Integrable.mono' hk (hi.aestronglyMeasurable.norm.pow 2)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
  simp only [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)]
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) _
  refine add_le_add ((norm_sum_le _ _).trans ?_) (hC x (Ioc_subset_Icc_self hx))
  have hx' : ⌊x⌋₊ ≤ 6*N := by
    simpa only [Nat.floor_natCast] using Nat.floor_mono (show x ≤ (↑(6*N:ℕ):ℝ) by push_cast; exact hx.2)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hx')
    (fun _ _ _ => norm_nonneg _)

theorem energy_mul {a b Δ B R : ℝ} {f : ℝ → ℂ} (hd : 0 < Δ) (hv : Continuous v)
    (hb : ∀ x ∈ Icc a b, ‖v x‖ ≤ B)
    (hi : IntegrableOn f (Icc a b))
    (hs : IntegrableOn (fun x => ‖f x‖^2) (Ioc a b))
    (he : (∫ x in Ioc a b, ‖f x‖^2) ≤ R) :
    IntervalIntegrable (fun β => ‖arc a b (v*f) β‖^2) volume (-Δ) Δ ∧
      (∫ β in -Δ..Δ, ‖arc a b (v*f) β‖^2) ≤ B^2*R := by
  have hvf : IntegrableOn (v*f) (Ioc a b) :=
    (IntegrableOn.continuousOn_mul hv.continuousOn hi isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hm (x : ℝ) (hx : x ∈ Ioc a b) : ‖(v*f) x‖^2 ≤ B^2*‖f x‖^2 := by
    rw [Pi.mul_apply, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hb x (Ioc_subset_Icc_self hx)) _) (sq_nonneg _)
  have hvs : IntegrableOn (fun x => ‖(v*f) x‖^2) (Ioc a b) := by
    apply Integrable.mono' (hs.const_mul (B^2)) (hvf.aestronglyMeasurable.norm.pow 2)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    simp only [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)]
    exact hm x hx
  obtain ⟨ha,ha'⟩ := arc_energy hd hvf hvs
  refine ⟨ha,ha'.trans ((setIntegral_mono_on hvs (hs.const_mul (B^2))
    measurableSet_Ioc hm).trans ?_)⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left he (sq_nonneg _)

lemma cost {X R Δ T : ℝ} (hX : 0 < X) (hR : 0 ≤ R) (ht : 1 ≤ T) (he : T = 4*X*Δ) :
    4 * (16^2 * (R*T) + (16/X)^2 * (R*X^2/T) + (8*Δ)^2 * (16^2 * (R*X^2/T))) ≤
      10^4 * R*T := by
  have ht0 : 0 < T := by linarith
  rw [show (16/X)^2 * (R*X^2/T) = 16^2*R/T by field_simp,
    show (8*Δ)^2 * (16^2 * (R*X^2/T)) = 1024 * R*T by rw [he] at ht0 ⊢; field_simp; ring]
  have h1 := div_le_self (by positivity : 0 ≤ 16^2*R) ht
  linarith only [h1, le_mul_of_one_le_right hR ht, hR]

lemma weighted_cont (N : ℕ) (v : ℝ → ℂ) (w : ℕ → ℂ) : Continuous (weightedPoly N v w) := by
  unfold weightedPoly phase
  fun_prop

theorem tapered_energy (p : Taper N v d) (w : ℕ → ℂ) {Δ T R : ℝ}
    (hN : 16 ≤ N) (hd : 0 < Δ) (hT : 1 ≤ T) (he : T = 4*N*Δ) (hR : 0 ≤ R)
    (hG : ∀ x ∈ Icc (N:ℝ) (6*N), HasDerivAt G (D x) x)
    (hc : ContinuousOn D (Icc (N:ℝ) (6*N)))
    (hlo : (∫ x in Ioc (N:ℝ) (6*N), ‖D x‖^2) ≤ R*T)
    (hhi : (∫ x in Ioc (N:ℝ) (6*N), ‖cumul w x - G x‖^2) ≤ R*(N:ℝ)^2/T) :
    (∫ β in -Δ..Δ, ‖weightedPoly N v w β‖^2) ≤ 10^4 * R*T := by
  have hn : (16:ℝ) ≤ N := by exact_mod_cast hN
  have hgc : ContinuousOn G (Icc (N:ℝ) (6*N)) :=
    fun x hx => (hG x hx).continuousAt.continuousWithinAt
  have hi := (cumul_int w (b := 6*(N:ℝ)) (Nat.cast_nonneg N)).sub
    (hgc.integrableOn_Icc (μ := volume))
  have hs := error_integrable w hgc
  obtain ⟨i₀,e₀⟩ := energy_mul hd p.continuous p.bound hc.integrableOn_Icc
    ((hc.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self) hlo
  obtain ⟨i₁,e₁⟩ := energy_mul hd p.cont p.slope hi hs hhi
  obtain ⟨i₂,e₂⟩ := energy_mul hd p.continuous p.bound hi hs hhi
  have i₃ := i₂.const_mul ((8*Δ)^2)
  refine (intervalIntegral.integral_mono_on (neg_le_self hd.le)
    (((weighted_cont N v w).norm.pow 2).intervalIntegrable _ _)
    (((i₀.add i₁).add i₃).const_mul 4) ?_).trans ?_
  · intro β hβ
    simp only [Pi.pow_apply, tapered_sum p w hG hc]
    have h := four_sq (arc N (6*N) (v*D) β) (arc N (6*N) (d*(cumul w-G)) β)
      (rate β * arc N (6*N) (v*(cumul w-G)) β) 0
    rw [add_zero,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,norm_mul,mul_pow] at h
    refine h.trans ?_
    gcongr
    exact rate_le hβ
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (i₀.add i₁) i₃,
    intervalIntegral.integral_add i₀ i₁, intervalIntegral.integral_const_mul]
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add e₀ e₁)
    (mul_le_mul_of_nonneg_left e₂ (sq_nonneg _))) (by norm_num : (0:ℝ) ≤ 4)) ?_
  exact cost (by linarith : 0 < (N:ℝ)) hR hT he

/-- Two logarithms suffice in the mean square, even for the
weight belonging to the normalized derivative. -/
theorem char_value (hg : PrimitiveGRH) (hN : 16 ≤ N) (p : Taper N v d)
    {q : ℕ} [NeZero q] (hq : (q:ℝ) ≤ 4*N) (χ : DirichletCharacter ℂ q)
    {Δ : ℝ} (hΔ : 1/(4*(N:ℝ)) ≤ Δ) (hu : Δ ≤ 1/2) :
    (∫ β in -Δ..Δ, ‖weightedPoly N v (charCoeff χ) β‖^2) ≤
      10^48 * Real.log (3*(N:ℝ))^2 * (4*N) * Δ := by
  have hn : (16:ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : 0 < 4*(N:ℝ) := by positivity
  have hd : 0 < Δ := lt_of_lt_of_le (by positivity) hΔ
  have ht : 1 ≤ 4*(N:ℝ)*Δ := by rw [mul_comm]; exact (div_le_iff₀ hn0).mp hΔ
  have htu : 4*(N:ℝ)*Δ ≤ 4*N := mul_le_of_le_one_right hn0.le (by linarith)
  obtain ⟨G,D,hG,hc,hlo,hhi⟩ := Local.bulk_profile hg N hN _ ht htu q hq χ
  exact (tapered_energy p (charCoeff χ) hN hd ht rfl
    (by positivity : 0 ≤ 10^44 * Real.log (3*(N:ℝ))^2) hG hc hlo hhi).trans_eq (by ring)

end
end GRHDeep.Weighted
