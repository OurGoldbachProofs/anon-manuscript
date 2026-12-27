import Mathlib
import EffectivePCFAndArborealGalois.ArborealInterfaces
import EffectivePCFAndArborealGalois.BinaryPortraits

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectivePCFAndArborealGalois.DepthChoice

export EffectivePCFAndArborealGalois.ArborealInterfaces (logarithmicIntegral chebError)
export EffectivePCFAndArborealGalois.BinaryPortraits (W order)

noncomputable def depth (t : ℝ) := Nat.log 2 ⌊t/8⌋₊

variable {t : ℝ}

theorem window (ht : 256 ≤ t) :
    (2:ℝ)^(depth t) ≤ t/8 ∧ Real.log t ≤ 2*((depth t:ℝ)+2) := by
  have hp : 0 < t/8 := by linarith
  have hm := Nat.floor_pos.mpr (show 1 ≤ t/8 by linarith)
  have hl := Nat.pow_log_le_self 2 hm.ne'
  have hu := (Nat.floor_lt hp.le).mp (Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊t/8⌋₊)
  push_cast at hu
  have he : t ≤ (2:ℝ)^(depth t + 4) := by
    rw [pow_add]
    rw [Nat.succ_eq_add_one, pow_succ] at hu
    unfold depth
    linarith
  have ha := Real.log_le_log (by linarith : 0 < t) he
  rw [Real.log_pow] at ha
  push_cast at ha
  refine ⟨le_trans (by exact_mod_cast hl) (Nat.floor_le hp.le), ?_⟩
  nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
    Nat.cast_nonneg (α := ℝ) (depth t)]

theorem degree_bound (ht : 256 ≤ t) (H : Subgroup (W (depth t))) :
    (Nat.card H : ℝ) ≤ Real.exp (t/8) := by
  have h : Nat.card H ≤ Nat.card (W (depth t)) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  rw [order] at h
  have hu := h.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le _ _))
  apply le_trans (by exact_mod_cast hu : (Nat.card H : ℝ) ≤ (2:ℝ)^(2^(depth t)))
  calc
    _ ≤ Real.exp 1 ^ (2^(depth t)) :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, mul_one, Real.exp_le_exp]
      exact_mod_cast (window ht).1

theorem exp_scale (ht : 256 ≤ t) : t ≤ Real.exp (t/8) := by
  have he := Real.add_one_le_exp (t/16)
  rw [show t/8 = t/16 + t/16 by ring, Real.exp_add]
  nlinarith [Real.exp_pos (t/16)]

theorem cube_bound (ht : 256 ≤ t) : t^3 * Real.exp (5*t/8) ≤ Real.exp t := by
  have he := pow_le_pow_left₀ (show 0 ≤ t by linarith) (exp_scale ht) 3
  apply le_trans (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le)
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  norm_num
  linarith

theorem error_bound (ht : 256 ≤ t) {d D C : ℝ} (hd : 0 ≤ d)
    (hd' : d ≤ Real.exp (t/8)) (hC : 1 ≤ C) (hD : D ≤ C*t*d) :
    chebError (Real.exp t) D d ≤ 3*C*Real.exp t / t^2 := by
  have ht' : 0 < t := by linarith
  have hc : 0 < C := by linarith
  have hπ := Real.pi_gt_three
  have hπ' := Real.pi_pos
  have hs : Real.sqrt (Real.exp t) = Real.exp (t/2) := by
    rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le,
      sq, ← Real.exp_add]
    congr 1
    ring
  have h1 : 1/(2*Real.pi) + 3/t ≤ 1 := by
    have h : 1/(2*Real.pi) ≤ (1:ℝ)/2 := by rw [div_le_iff₀ (by positivity)]; linarith
    have hh : 3/t ≤ 1/2 := by rw [div_le_iff₀ ht']; linarith
    linarith
  have h2 : t/(8*Real.pi) + 1/(4*Real.pi) + 6/t ≤ t := by
    have ha : t/(8*Real.pi) ≤ t/2 := by rw [div_le_iff₀ (by positivity)]; nlinarith
    have hb : 1/(4*Real.pi) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
    have hh : 6/t ≤ 1 := by rw [div_le_iff₀ ht']; linarith
    linarith
  unfold chebError
  rw [hs, Real.log_exp]
  have h3 : t*d ≤ C*t*d := by
    nlinarith [mul_le_mul_of_nonneg_right hC (mul_nonneg ht'.le hd)]
  calc
    _ ≤ Real.exp (t/2) * (3*C*t*d) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      have hb := (mul_le_mul_of_nonneg_left hD
          (show 0 ≤ 1/(2*Real.pi)+3/t by positivity)).trans
        (mul_le_of_le_one_left (by positivity) h1)
      linarith [mul_le_mul_of_nonneg_right h2 hd, mul_nonneg ht'.le hd]
    _ ≤ Real.exp (t/2) * (3*C*t*Real.exp (t/8)) := by gcongr
    _ = 3*C*t*Real.exp (5*t/8) := by
      rw [show 5*t/8 = t/2+t/8 by ring, Real.exp_add]; ring
    _ ≤ _ := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left (cube_bound ht) hc.le]

theorem integral_lower (ht : 256 ≤ t) : Real.exp t / (2*t) ≤ logarithmicIntegral (Real.exp t) := by
  have hp : 0 < t := by linarith
  have htop : 4 ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have hu : 2 ≤ Real.exp t := by linarith
  have hc : ContinuousOn (fun u => 1 / Real.log u) (Set.Icc 2 (Real.exp t)) := by
    apply continuousOn_const.div (Real.continuousOn_log.mono ?_) ?_
    · intro u hu'
      have := hu'.1
      exact (show u ≠ 0 by linarith)
    · exact fun u hu' => (Real.log_pos (by linarith [hu'.1])).ne'
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hu
    (intervalIntegrable_const (c := 1/t)) (hc.intervalIntegrable_of_Icc hu)
    (fun u h => one_div_le_one_div_of_le (Real.log_pos (by linarith [h.1]))
      ((Real.log_le_log (by linarith [h.1]) h.2).trans_eq (Real.log_exp t)))
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  apply le_trans _ h
  field_simp
  linarith

end EffectivePCFAndArborealGalois.DepthChoice

#print axioms EffectivePCFAndArborealGalois.DepthChoice.window
#print axioms EffectivePCFAndArborealGalois.DepthChoice.degree_bound
#print axioms EffectivePCFAndArborealGalois.DepthChoice.exp_scale
#print axioms EffectivePCFAndArborealGalois.DepthChoice.cube_bound
#print axioms EffectivePCFAndArborealGalois.DepthChoice.error_bound
#print axioms EffectivePCFAndArborealGalois.DepthChoice.integral_lower
