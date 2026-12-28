import KneserPoulsenHigherLiftSystems.KphMonotone
import KneserPoulsenHigherLiftSystems.KphInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace KneserPoulsenHigherLiftSystems

namespace Soft

def offset (a : ℝ) : ℝ := if 0 < a then 0 else 1
def obs (a u : ℝ) := (1+u)⁻¹ - offset a
def profile (a u s : ℝ) := (u*Real.exp (a*s)) / (1 + u*Real.exp (a*s))^2

theorem profile_integral {a u : ℝ} (ha : a ≠ 0) (hu : 0 < u) :
    a * (∫ s in Set.Ioi (0:ℝ), profile a u s) = obs a u := by
  let f (s : ℝ) := (1 + u*Real.exp (a*s))⁻¹
  have hd (s : ℝ) (_ : s ∈ Set.Ici (0:ℝ)) : HasDerivAt f (-a*profile a u s) s := by
    have h := (((((hasDerivAt_id' s).const_mul a).exp).const_mul u).const_add 1).inv
      (by positivity : 1 + u*Real.exp (a*s) ≠ 0)
    convert h using 1
    unfold profile
    ring
  have hl : Filter.Tendsto f Filter.atTop (nhds (offset a)) := by
    rcases ha.lt_or_gt with hn | hp
    · rw [offset,ite_eq_right (not_lt.mpr hn.le)]
      have ht : Filter.Tendsto (fun s : ℝ => Real.exp (a*s)) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg hn)
      simpa only [mul_zero,add_zero,inv_one] using
        ((ht.const_mul u).const_add 1).inv₀ (by simp)
    rw [offset,ite_eq_left hp]
    have ht : Filter.Tendsto (fun s : ℝ => Real.exp (a*s)) Filter.atTop Filter.atTop :=
      Real.tendsto_exp_atTop.comp (Filter.tendsto_id.const_mul_atTop hp)
    exact (Filter.tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one)
      (ht.const_mul_atTop hu)).inv_tendsto_atTop
  have he : (∫ s in Set.Ioi (0:ℝ), -a*profile a u s) = offset a - f 0 := by
    have h (s) : 0 ≤ profile a u s := by unfold profile; positivity
    rcases ha.lt_or_gt with hn | hp
    · exact MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hd
        (fun s _ => mul_nonneg (neg_nonneg.mpr hn.le) (h s)) hl
    exact MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonpos' hd
      (fun s _ => mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.le) (h s)) hl
  rw [MeasureTheory.integral_const_mul] at he
  simp only [f,mul_zero,Real.exp_zero,mul_one] at he
  unfold obs
  linarith only [he]

theorem planar (g : ℝ → ℝ) :
    (∫ y : Space 2, g (‖y‖^2)) = Real.pi * ∫ s in Set.Ioi (0:ℝ), g s := by
  have H := MeasureTheory.integral_fun_norm_addHaar
    (MeasureTheory.volume : MeasureTheory.Measure (Space 2)) (fun t => g (t^2))
  have hv : MeasureTheory.volume.real (Metric.ball (0 : Space 2) 1) = Real.pi := by
    rw [MeasureTheory.measureReal_def,InnerProductSpace.volume_ball_of_dim_even
      (k := 1) finrank_euclideanSpace_fin]
    simp [ENNReal.toReal_ofReal Real.pi_pos.le]
  rw [H,hv,finrank_euclideanSpace_fin,← MeasureTheory.integral_comp_rpow_Ioi g
    (by norm_num : (2:ℝ) ≠ 0)]
  norm_num [smul_eq_mul,Real.rpow_two]
  simp_rw [mul_assoc,MeasureTheory.integral_const_mul]
  ring

abbrev Plus (d : ℕ) := WithLp 2 (Space d × Space 2)

def embed {d : ℕ} (x : Space d) : Plus d := WithLp.toLp 2 (x,0)

variable {ι : Type} [Fintype ι] {d : ℕ}

theorem total_pos [Nonempty ι] {E : Type} [NormedAddCommGroup E]
    (a : ℝ) (w : ι → ℝ) (p : ι → E) (x : E) : 0 < total a w p x :=
  Finset.sum_pos (fun i _ => weight_pos a w p x i) Finset.univ_nonempty

theorem shell_factor (a : ℝ) (p : ι → Space d) (w : ι → ℝ) (x : Space d) (y : Space 2) :
    shell a w (embed ∘ p) (WithLp.toLp 2 (x,y)) = profile a (total a w p x) (‖y‖^2) := by
  have ht : total a w (embed ∘ p) (WithLp.toLp 2 (x,y)) =
      total a w p x * Real.exp (a*‖y‖^2) := by
    unfold total
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    unfold weight
    rw [WithLp.prod_norm_sq_eq_of_L2,← Real.exp_add]
    simp only [Function.comp_apply,embed,WithLp.sub_fst,WithLp.sub_snd,WithLp.toLp_fst,
      WithLp.toLp_snd,sub_zero]
    congr 1
    ring
  rw [shell,den,ht,profile]

theorem slice [Nonempty ι] {a : ℝ} (ha : a ≠ 0) (p : ι → Space d) (w : ι → ℝ) :
    a * mass a w (embed ∘ p) = Real.pi * ∫ x, obs a (total a w p x) := by
  let F := shell a w (embed ∘ p)
  have hp := WithLp.volume_preserving_toLp (Space d) (Space 2)
  have hm : MeasurableEmbedding (WithLp.toLp 2 : Space d × Space 2 → Plus d) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Space d) (Space 2)).symm.toHomeomorph.measurableEmbedding
  have hi := (hp.integrable_comp_emb hm).mpr (shell_int ha w (embed ∘ p))
  unfold mass
  rw [← hp.integral_comp hm F]
  change a * (∫ z, (F ∘ WithLp.toLp 2) z ∂(MeasureTheory.volume.prod MeasureTheory.volume)) = _
  rw [MeasureTheory.integral_prod _ hi,
    ← MeasureTheory.integral_const_mul,← MeasureTheory.integral_const_mul]
  congr 1
  funext x
  simp only [Function.comp_apply,shell_factor]
  rw [planar (profile a (total a w p x)),mul_left_comm,
    profile_integral ha (total_pos _ _ _ _)]

end Soft

end KneserPoulsenHigherLiftSystems
