import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! The maximum determinant construction, including dimension zero. -/
noncomputable section
open Module
namespace CondensedAnalytic.LiquidTheory.Approx
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [FiniteDimensional ℝ F]
variable {n : ℕ}

lemma continuous_volume (e : Basis (Fin n) ℝ F) :
    Continuous fun v : Fin n → F => ‖e.det v‖ := by
  simp_rw [Basis.det_apply]
  apply Continuous.norm
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  exact (e.coord i).continuous_of_finiteDimensional.comp (continuous_apply j)

lemma max_volume (e : Basis (Fin n) ℝ F) :
    ∃ v : Fin n → F, 0 < ‖e.det v‖ ∧ (∀ i, ‖v i‖ ≤ 1) ∧
      ∀ w : Fin n → F, (∀ i, ‖w i‖ ≤ 1) → ‖e.det w‖ ≤ ‖e.det v‖ := by
  let := FiniteDimensional.proper ℝ F
  let K := Set.univ.pi (fun _ : Fin n => Metric.closedBall (0 : F) 1)
  have hc : IsCompact K := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hm (w : Fin n → F) : w ∈ K ↔ ∀ i, ‖w i‖ ≤ 1 := by
    simp [K, Set.pi, Metric.mem_closedBall]
  let w := fun i => ‖e i‖⁻¹ • e i
  have hw : w ∈ K := by
    apply (hm w).mpr
    intro i
    have h := norm_pos_iff.mpr (e.ne_zero i)
    unfold w
    rw [ norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ h.ne']
  obtain ⟨v,hv,hmax⟩ := hc.exists_isMaxOn ⟨w,hw⟩ (continuous_volume e).continuousOn
  refine ⟨v,lt_of_lt_of_le ?_ (hmax hw),(hm v).mp hv, fun x hx => hmax ((hm _).mpr hx)⟩
  change 0 < ‖e.det (fun i => ‖e i‖⁻¹ • e i)‖
  rw [AlternatingMap.map_smul_univ, Basis.det_self, smul_eq_mul, mul_one, norm_pos_iff]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (norm_ne_zero_iff.mpr (e.ne_zero i))

theorem auerbach (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] :
    ∃ b : Basis (Fin (finrank ℝ F)) ℝ F, (∀ i, ‖b i‖ ≤ 1) ∧
      ∀ i, ‖(b.coord i).toContinuousLinearMap‖ ≤ 1 := by
  let e := finBasis ℝ F
  obtain ⟨v,hv,hn,hu⟩ := max_volume e
  obtain ⟨hi,hs⟩ := e.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr (norm_pos_iff.mp hv))
  let b := Basis.mk hi hs.ge
  refine ⟨b,fun i => by rw [show b = Basis.mk hi hs.ge from rfl, Basis.mk_apply]; exact hn i,fun i => ?_⟩
  apply ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one
  intro x hx
  have hm : ‖e.det (Function.update v i x)‖ ≤ ‖e.det v‖ := by
    apply hu
    intro j
    by_cases he : j = i
    · subst j
      simp [hx]
    simpa only [Function.update_of_ne he] using hn j
  have hc : e.det v * (b.coord i x) = e.det (Function.update v i x) :=
    DFunLike.congr_fun (e.det_smul_mk_coord_eq_det_update hi hs.ge i) x
  change ‖b.coord i x‖ ≤ 1
  rw [← hc, norm_mul] at hm
  exact le_of_mul_le_mul_left (hm.trans (mul_one _).ge) hv

end CondensedAnalytic.LiquidTheory.Approx
