import AlgebraicLifting.Uniqueness.Extrusion

/-! Sandwich the ball between short segments and the sum of the coordinate
segments. This detects precisely when its first variation vanishes. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Uniqueness
open MeasureTheory Filter Topology Finset MixedVolume AlgebraicLifting.Convex LogConcave
open scoped Pointwise
namespace Flat
open Fan Module
variable {n : ℕ} {P Q : Set (V n)}

theorem varying_add {R : Set (V n)} (p : Body P) (q : Body Q) (r : Body R) :
    variation P (Q+R) = variation P Q + variation P R := by
  simp only [variation,term,coeff_one P _ 0,mixed_add (fun _ => p) 0 q r,add_div,mul_add]

theorem varying_scale (p : Body P) (q : Body Q) {a : ℝ} (ha : 0 ≤ a) :
    variation P (a • Q) = a * variation P Q := by
  simp only [variation,term,coeff_one P _ 0,mixed_smul (fun _ => p) 0 q ha]
  ring

theorem big_ball (v : V n) :
    ∃ a : ℝ, 0 < a ∧ segment ℝ 0 v ⊆ a • unitBall (Fin (n+1)) := by
  let u := (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin (n+1)))
  let a := ‖u‖ + 1
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a,ha,(((unitBall_body _).smul a).convex).segment_subset ?_ ?_⟩
  · exact ⟨0,show (0 : EuclideanSpace ℝ (Fin (n+1))) ∈ Metric.closedBall 0 1 from
      Metric.mem_closedBall_self (by norm_num),smul_zero _⟩
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ ha.ne']
  change a⁻¹ • u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 1
  rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_pos.mpr ha).le,
    inv_mul_le_iff₀ ha,mul_one]
  exact le_add_of_nonneg_right zero_le_one

def slab (i : Fin (n+1)) : Set (V n) :=
  segment ℝ 0 (Pi.single i 1) + segment ℝ 0 (-Pi.single i 1)

theorem ball_in_box : unitBall (Fin (n+1)) ⊆ ∑ i, slab i := by
  intro x hx
  have he (i : Fin (n+1)) : x i • (Pi.single i 1 : V n) ∈ slab i := by
    let u := (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin (n+1)))
    have hu : u ∈ Metric.closedBall 0 1 := hx
    rw [Metric.mem_closedBall,dist_zero_right] at hu
    have ha : ‖x i‖ ≤ 1 := (PiLp.norm_apply_le u i).trans hu
    rw [Real.norm_eq_abs,abs_le] at ha
    let e : V n := Pi.single i 1
    rcases le_total 0 (x i) with h|h
    · refine Set.mem_add.mpr ⟨_,?_,0,left_mem_segment ℝ 0 (-e),add_zero _⟩
      rw [segment_eq_image]
      exact ⟨x i,⟨h,ha.2⟩,by simp⟩
    refine Set.mem_add.mpr ⟨0,left_mem_segment ℝ 0 e,_,?_,zero_add _⟩
    rw [segment_eq_image]
    exact ⟨-x i,⟨neg_nonneg.mpr h,neg_le.mpr ha.1⟩,by simp⟩
  have h (s : Finset (Fin (n+1))) :
      (∑ i ∈ s, x i • (Pi.single i 1 : V n)) ∈ ∑ i ∈ s, slab i := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [sum_insert hi,sum_insert hi]
      exact Set.add_mem_add (he i) ih
  simpa only [← Pi.single_smul,smul_eq_mul,mul_one,univ_sum_single] using h univ

theorem surface_zero_iff (p : Body P) (hz : volume.real P = 0) :
    surface P = 0 ↔ finrank ℝ (vectorSpan ℝ P) < n := by
  rw [flat_iff p hz]
  constructor
  · intro he v
    obtain ⟨a,ha,hv⟩ := big_ball v
    have h := variation_mono p (Body.segment v) ((unitBall_body _).smul a) hv
    unfold surface at he
    rw [varying_scale p (unitBall_body _) ha.le,he,mul_zero] at h
    exact le_antisymm ((segment_le p hz v).trans h) measureReal_nonneg
  intro h
  have hb (i : Fin (n+1)) : Body (slab i) := (Body.segment _).add (Body.segment _)
  have he (s : Finset (Fin (n+1))) : variation P (∑ i ∈ s, slab i) = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      rw [sum_empty,variation,term,coeff_one P _ 0,mixed_zero,zero_div,mul_zero]
    | @insert i s hi ih =>
      rw [sum_insert hi,varying_add p (hb i) (Body.sum slab hb s),ih,slab,
        varying_add p (Body.segment _) (Body.segment _),zero_variation p hz h,
        zero_variation p hz h,add_zero,add_zero]
  exact le_antisymm ((variation_mono p (unitBall_body _) (Body.sum slab hb univ)
    ball_in_box).trans_eq (he univ)) (mul_nonneg (by positivity) (term_nonneg p (unitBall_body _) 1))

end Flat
end AlgebraicLifting.Uniqueness
