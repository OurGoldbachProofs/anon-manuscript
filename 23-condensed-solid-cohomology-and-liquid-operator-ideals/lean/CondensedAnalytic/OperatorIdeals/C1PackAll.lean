import CondensedAnalytic.OperatorIdeals.C1Packet

/-! Accumulating the savings, then reconstructing the residual by columns.
The cube-root tangent estimate uses just the one weighted residual bound. -/
noncomputable section
namespace CondensedAnalytic.OperatorIdeals.C1
open CondensedAnalytic.LiquidTheory.Price Finset
variable {I J E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {u : I → ℝ} {v : J → ℝ} {s : Finset I} {t : Finset J}
  {φ : I → E →L[ℝ] ℝ} {z : J → G} {C : I → J → ℝ}
  {T : E →L[ℝ] G} {P U K L X : ℝ}

theorem pack_rec (hp : 0 < P) (hU : 0 < U) (hl : light P U)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hφ : ∀ i, ‖φ i‖ ≤ 1) (hz : ∀ j, ‖z j‖ ≤ v j)
    (hC : ∀ i ∈ s, ∀ j ∈ t, |C i j| ≤ u i)
    (hm : ∀ i ∈ s, unitBound P U (u i)) :
    Packed v z t (block φ C z s t)
      (groupCost P U / U * mass u s * root (mass v t))
      (allowance P U (mass u s) (total u s)) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases group_select hp hU hl hu hm with h|⟨p,hs,he,hb⟩
    · have hg : 0 ≤ groupCost P U := by
        unfold groupCost extra
        exact div_nonneg (by positivity) (root_nn hU.le)
      exact (pack_none hv hφ hC).mono hv
        (mul_nonneg (mul_nonneg (div_nonneg hg hU.le) (mass_nn hu _))
          (root_nn (mass_nn hv _))) h
    have hp' : p.Nonempty := card_pos.mp (he.trans_gt (by norm_num [batch]))
    have hsub : s \ p ⊂ s := sdiff_ssubset hs hp'
    have h := pack_group he hu hv hφ hz (fun i hi => hC i (hs hi))
    have hk := ih (s \ p) hsub (fun i hi => hC i (sdiff_subset hi))
      (fun i hi => hm i (sdiff_subset hi))
    rw [block_rows hs]
    refine (h.add hv hk).mono hv ?_ ?_
    · have hsum : mass u s = mass u p + mass u (s \ p) := by
        rw [add_comm]
        exact (sum_sdiff hs).symm
      rw [hsum,mul_add,add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hb (root_nn (mass_nn hv _))) le_rfl
    have hsum : mass u s = mass u p + mass u (s \ p) := by
      rw [add_comm]
      exact (sum_sdiff hs).symm
    have htot : total u s = total u p + total u (s \ p) := by
      rw [add_comm]
      exact (sum_sdiff hs).symm
    rw [hsum,htot]
    exact allowance_add _ _ _ _ _ _ hp hU (total_nn ..)

lemma root_tangent (hx : 0 ≤ X) (hl : 0 ≤ L) :
    3*(root L)^2*root X ≤ X + 2*L := by
  have h := mul_nonneg (sq_nonneg (root X-root L))
    (add_nonneg (root_nn hx) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (root_nn hl)))
  linarith only [h,root_cube hx,root_cube hl]

lemma bill_root (hv : ∀ j, 0 ≤ v j) (hz : ∀ j, ‖z j‖ ≤ v j)
    (R : J → E →L[ℝ] ℝ) (t : Finset J) :
    Fits (bill z t R) (∑ j ∈ t, root (v j)*root ‖R j‖) := by
  refine Fits.sum _ _ _ fun j _ => ?_
  rw [← root_mul (hv _) (norm_nonneg _),mul_comm (v j)]
  exact (Fits.atom ..).mono (root_mono (by positivity)
    (mul_le_mul_of_nonneg_left (hz _) (norm_nonneg _)))

theorem Packed.toFits (hv : ∀ j, 0 ≤ v j) (hz : ∀ j, ‖z j‖ ≤ v j)
    (h : Packed v z t T K L) (hL : 0 < L) :
    Fits T (root L * pay v t + K) := by
  obtain ⟨R,hR,hb⟩ := h
  have hf := (bill_root hv hz R t).add hR
  rw [add_sub_cancel] at hf
  refine hf.mono (add_le_add_left ?_ _)
  apply le_of_mul_le_mul_left _ (show 0 < 3*(root L)^2 by
    have := root_pos hL
    positivity)
  have hh (j) (_ : j ∈ t) :
      3*(root L)^2*(root (v j)*root ‖R j‖) ≤ root (v j)*‖R j‖ + 2*L*root (v j) := by
    linarith only [mul_le_mul_of_nonneg_left
      (root_tangent (norm_nonneg (R j)) hL.le) (root_nn (hv j))]
  have hg := sum_le_sum hh
  rw [← mul_sum,sum_add_distrib,← mul_sum] at hg
  rw [show 3*(root L)^2*(root L*pay v t) = 3*L*pay v t by
    rw [← mul_assoc, mul_assoc 3,← pow_succ,root_cube hL.le]]
  unfold pay at *
  linarith only [hg,hb]

theorem compressed (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hφ : ∀ i, ‖φ i‖ ≤ 1) (hz : ∀ j, ‖z j‖ ≤ v j)
    (hC : ∀ i ∈ s, ∀ j ∈ t, |C i j| ≤ u i) (hU : 0 < mass u s)
    (hl : light (total u s) (mass u s))
    (hm : ∀ i ∈ s, unitBound (total u s) (mass u s) (u i)) :
    Fits (block φ C z s t)
      (root ((1-loss)*mass u s)*pay v t + groupCost (total u s) (mass u s)*root (mass v t)) := by
  have hp := total_pos hu hU
  have h := pack_rec hp hU hl hu hv hφ hz hC hm
  rw [div_mul_cancel₀ _ hU.ne'] at h
  exact Packed.toFits hv hz (h.mono hv le_rfl (group_boundary _ _ hp hU))
    (mul_pos (by norm_num [loss]) hU)

end CondensedAnalytic.OperatorIdeals.C1
