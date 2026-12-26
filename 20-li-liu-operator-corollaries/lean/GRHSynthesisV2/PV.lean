module

/- Fourier inversion adapts GRHCanon.FiniteFourier and GRHSynthesis.PolyaVinogradov (Apache-2.0). -/
public import GRHSynthesisV2.PVHarmonic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHSynthesisV2
noncomputable section
set_option maxHeartbeats 1000000
open GRHPillars GRHPillars.Ar GRHApplications Finset Real GRHCanon.MV
open scoped Classical
variable {q M N Y : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

namespace MV
open GRHPillars.Sharp
open GRHSynthesis.MV (absolute_harmonic)

/-- The chord bound allows quadratic remainders to be doubled twice. -/
theorem doubling {u C : ℝ}
    (h : ‖phase u - 1 - arg u‖ ≤ C * ‖arg u‖^2) :
    ‖phase (u+u) - 1 - arg (u+u)‖ ≤ (2*C+1)/4 * ‖arg (u+u)‖^2 := by
  have hh : ‖phase u - 1‖ ≤ ‖arg u‖ := by
    have hp : phase u = Complex.exp (Complex.I * ((2*π*u : ℝ) : ℂ)) := by
      unfold phase; congr 1; push_cast; ring
    rw [hp]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq ?_
    rw [arg_norm,Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
  have ha : ‖arg (u+u)‖ = 2 * ‖arg u‖ := by
    rw [arg_norm,arg_norm,← two_mul u,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]; ring
  rw [ha,phase_plus, show arg (u+u) = arg u + arg u by unfold arg; push_cast; ring,
    show phase u * phase u - 1 - (arg u + arg u) =
      (phase u - 1)^2 + ((phase u-1-arg u) + (phase u-1-arg u)) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_pow]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hh 2,(norm_add_le _ _).trans (add_le_add h h)]

theorem phase_error {u : ℝ} (hu : |u| ≤ 1/2) :
    ‖phase u - 1 - arg u‖ ≤ 5/8 * ‖arg u‖^2 := by
  have h : ‖arg (u/4)‖ ≤ 1 := by
    rw [arg_norm,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4)]
    nlinarith only [hu,pi_lt_four,abs_nonneg u]
  have hm : ‖phase (u/4) - 1 - arg (u/4)‖ ≤ 1 * ‖arg (u/4)‖^2 := by
    rw [one_mul]
    exact Complex.norm_exp_sub_one_sub_id_le h
  have h₂ := doubling (doubling hm)
  rw [show u/4+u/4+(u/4+u/4) = u by ring] at h₂
  norm_num at h₂ ⊢
  exact h₂

theorem linear_error (N : ℕ) {u : ℝ} (h0 : u ≠ 0) (hu : |u| ≤ 1/2) :
    ‖GRHApex.Full.linearSum N u - (phase (((N:ℝ)+1)*u) - phase u) / arg u‖ ≤ 2 := by
  have ha : 0 < ‖arg u‖ := by rw [arg_norm]; exact mul_pos (by positivity) (abs_pos.mpr h0)
  have he : GRHApex.Full.linearSum N u * (phase u - 1) =
      phase (((N:ℝ)+1)*u) - phase u := by
    have ht : GRHApex.Full.linearSum N u =
        phase u * ∑ k ∈ range N, phase u ^ k := by
      unfold GRHApex.Full.linearSum GRHApex.Full.block
      rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      unfold phase
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [ht,mul_assoc,geom_sum_mul, mul_sub, mul_one]
    congr 1
    unfold phase
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hap := norm_pos_iff.mp ha
  have hp := abs_pos.mpr h0
  rw [← he, ← neg_sub, norm_neg, div_sub' hap, mul_comm (arg u),
    ← mul_sub, norm_div, norm_mul]
  refine (div_le_div_of_nonneg_right (mul_le_mul (GRHApex.Full.norm_linear h0 hu)
    (phase_error hu) (norm_nonneg _) (by positivity)) ha.le).trans ?_
  rw [arg_norm]
  have hpi := Real.pi_pos
  field_simp
  linarith [Real.pi_lt_d2]

theorem half_error (χ : DirichletCharacter ℂ q) (N H : ℕ) (hH : 2*H ≤ q)
    {s : ℝ} (hs : |s| = 1) :
    ‖halfSum χ N H s - ((q:ℂ) / arg s) *
      (harmonicSum χ H (((N:ℝ)+1)*(s/q)) - harmonicSum χ H (s/q))‖ ≤ 2 * H := by
  rw [halfSum,harmonicSum,harmonicSum,← sum_sub_distrib,mul_sum,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 2 ?_).trans_eq
    (by simp [nsmul_eq_mul,mul_comm]))
  intro h hh
  obtain ⟨h1,h2⟩ := mem_Icc.mp hh
  have hp : 0 < h := h1
  have hq0 := NeZero.pos q
  let u := h*(s/(q:ℝ))
  have hu : |u| = (h:ℝ)/q := by
    unfold u
    rw [abs_mul,abs_div,hs,abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (Nat.cast_nonneg _),← mul_div_assoc,mul_one]
  have h0 := abs_pos.mp (show 0 < |u| by rw [hu]; positivity)
  have hm : |u| ≤ 1/2 := by
    rw [hu,div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm]
    exact_mod_cast (by omega : 2*h ≤ q)
  have ht := linear_error N h0 hm
  refine le_trans ?_ ((mul_le_of_le_one_left (norm_nonneg (GRHApex.Full.linearSum N u -
    (phase (((N:ℝ)+1)*u) - phase u) / arg u)) (χ.norm_le_one h)).trans ht)
  rw [← norm_mul]
  apply le_of_eq
  congr 1
  rw [show (h:ℝ)*(((N:ℝ)+1)*(s/q)) = ((N:ℝ)+1)*u by unfold u; ring]
  have hn : arg s ≠ 0 := norm_pos_iff.mp (by rw [arg_norm,hs]; positivity)
  rw [show arg u = arg s * h / q by unfold u arg; push_cast; ring]
  unfold u
  field_simp


theorem small {x : ℝ} (hl : 1/3 ≤ x) (hu : x ≤ 5) :
    exp x + exp x ≤ 157/25 * (10*x - 1) := by
  by_cases h : x ≤ 1
  · linarith only [hl,exp_le_exp.mpr h,exp_one_lt_three]
  by_cases h' : x ≤ 3
  · have he : exp 3 ≤ 27 := by
      rw [show (3:ℝ) = (3:ℕ)*1 by norm_num, exp_nat_mul]
      exact (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le _).trans (by norm_num)
    linarith only [h,he, exp_le_exp.mpr h']
  have he : exp 5 ≤ 150 := by
    rw [show (5:ℝ) = (5:ℕ)*1 by norm_num, exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le
      (show exp 1 ≤ 2.72 by linarith [exp_one_lt_d9]) _).trans (by norm_num)
  have hp : 5 ≤ x*(6-x) := by nlinarith
  have hh : exp x ≤ 30*x := by
    apply le_of_mul_le_mul_left _ (exp_pos (5-x))
    rw [← exp_add, sub_add_cancel]
    linarith only [he,hp,mul_le_mul_of_nonneg_right (add_one_le_exp (5-x)) (by linarith : 0 ≤ x)]
  linarith only [hh,h']

theorem middle {x : ℝ} (hl : 5 ≤ x) (hu : x ≤ 134/25) :
    exp x ≤ 50*x - 54 := by
  have he : exp (134/25) ≤ 214 := by
    apply le_of_pow_le_pow_left₀ (by decide : (11:ℕ) ≠ 0) (by norm_num : (0:ℝ) ≤ 214)
    rw [← exp_nat_mul]
    refine (exp_le_exp.mpr (show (↑(11:ℕ):ℝ)*(134/25) ≤ (↑(59:ℕ):ℝ)*1 by norm_num)).trans ?_
    rw [exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le
      (show exp 1 ≤ 2.7183 by linarith [exp_one_lt_d9]) _).trans (by norm_num)
  have hp : 214 ≤ (50*x-54)*(1+134/25-x) := by
    nlinarith only [hl,hu,mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]
  apply le_of_mul_le_mul_left _ (exp_pos (134/25-x))
  rw [← exp_add,sub_add_cancel]
  linarith only [he,hp,mul_le_mul_of_nonneg_right (add_one_le_exp (134/25-x))
    (show 0 ≤ 50*x-54 by linarith)]

theorem endpoints (hg : PrimitiveGRH) (hq : 2 ≤ q) (hχ : χ.IsPrimitive) (hH : 2*N ≤ q)
    (α β : ℝ) (hβ : 2*|β| *N ≤ 1) :
    ‖harmonicSum χ N α‖ + ‖harmonicSum χ N β‖ ≤ 157/25 * (10*log (L q) - 1) := by
  have hN : N ≤ q := by omega
  have hl : 1/3 ≤ log (L q) := loglog_lower hq
  have hp : 0 < L q := zero_lt_one.trans_le (log_scale (NeZero.pos q))
  have ha : ‖harmonicSum χ N α‖ ≤ exp (log (L q)) := by
    rw [exp_log hp]; exact absolute_harmonic hN α
  rcases le_total (log (L q)) 5 with h|h
  · refine (add_le_add ha ?_).trans (small hl h)
    rw [exp_log hp]; exact absolute_harmonic hN β
  have he := harmonic hg hq hχ hN true β (fun _ => hβ) h
  norm_num [cost] at he
  rcases le_total (log (L q)) (134/25) with ht|ht
  · linarith only [ha,middle h ht,he,h]
  have hf := harmonic hg hq hχ hN false α (by simp) h
  norm_num [cost] at hf
  linarith only [he,hf,ht]

theorem half_bound (hg : PrimitiveGRH) (hq : 2 ≤ q) (hχ : χ.IsPrimitive)
    (H : ℕ) (hH : 2*H ≤ q) {s : ℝ} (hs : |s| = 1) :
    ‖halfSum χ N H s‖ ≤ 10 * q * log (log (3 * (q:ℝ))) := by
  have he := half_error χ N H hH hs
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add he le_rfl).trans ?_)
  rw [norm_mul, norm_div, Complex.norm_natCast,arg_norm,hs,mul_one]
  have hp : (q:ℝ) / (2 * π) ≤ q / (157/25) :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith [pi_gt_d2])
  have hh : 2*(H:ℝ) ≤ q := by exact_mod_cast hH
  have hb : 2*|s/(q:ℝ)| *H ≤ 1 := by
    rw [abs_div,hs,abs_of_nonneg (Nat.cast_nonneg _)]
    field_simp
    linarith
  have ht := endpoints hg hq hχ hH (((N:ℝ)+1)*(s/q)) _ hb
  refine (add_le_add le_rfl (mul_le_mul hp ((norm_sub_le _ _).trans ht)
    (norm_nonneg _) (by positivity))).trans ?_
  unfold L
  linarith only [hh]

end MV
/-- Conditional Pólya–Vinogradov for every primitive character. The upper
endpoint is unrestricted; the finite inversion already accounts for periods. -/
theorem polya_vinogradov (hg : PrimitiveGRH) (q : ℕ) (hq : 2 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (N : ℕ) :
    ‖∑ n ∈ Icc 1 N, χ n‖ ≤ 20 * √q * log (log (3 * (q:ℝ))) := by
  have : NeZero q := ⟨by omega⟩
  have hp : 0 < q := by omega
  apply le_of_mul_le_mul_right _ (by positivity : 0 < √(q:ℝ))
  have h := congrArg norm (fourier_identity hχ N)
  rw [norm_mul, DirichletCharacter.norm_gaussSum_stdAddChar hχ.inv, halves hq] at h
  rw [h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  refine (add_le_add (MV.half_bound (N := N) hg hq hχ.inv _ (by omega) (by norm_num : |(1:ℝ)| = 1))
    ((mul_le_of_le_one_left (norm_nonneg _) ((χ⁻¹).norm_le_one _)).trans
      (MV.half_bound (N := N) hg hq hχ.inv _ (by omega) (by norm_num : |(-1:ℝ)| = 1)))).trans_eq ?_
  linear_combination -20 * log (log (3 * (q:ℝ))) * Real.sq_sqrt (Nat.cast_nonneg q)

theorem polya_vinogradov_nonprincipal (hg : PrimitiveGRH) (q : ℕ) (hq : 2 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ n ∈ Icc 1 N, χ n‖ ≤ 40 * √q * log (log (3 * (q:ℝ))) := by
  simpa only [show (2:ℝ) * 20 = 40 by norm_num] using
    GRHCanon.induced_bound (by norm_num : (0:ℝ) ≤ 20) (polya_vinogradov hg) q hq χ hχ N

theorem polya_vinogradov_interval (hg : PrimitiveGRH) (q : ℕ) (hq : 2 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (M N : ℕ) :
    ‖∑ n ∈ Ioc M (M+N), χ n‖ ≤ 40 * √q * log (log (3 * (q:ℝ))) :=
  (GRHCanon.MV.interval _ (polya_vinogradov hg q hq χ hχ) M N).trans_eq (by ring)

theorem polya_vinogradov_interval_nonprincipal (hg : PrimitiveGRH) (q : ℕ) (hq : 2 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (M N : ℕ) :
    ‖∑ n ∈ Ioc M (M+N), χ n‖ ≤ 80 * √q * log (log (3 * (q:ℝ))) :=
  (GRHCanon.MV.interval _ (polya_vinogradov_nonprincipal hg q hq χ hχ) M N).trans_eq (by ring)

end
end GRHSynthesisV2
