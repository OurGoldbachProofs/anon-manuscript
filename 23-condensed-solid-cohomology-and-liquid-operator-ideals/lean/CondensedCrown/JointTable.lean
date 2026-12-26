import CondensedCrown.JointSample
import CondensedCrown.JointTriangular

/-! Reuse one family of projections on every subspace. On a band of
dimensions the weighted mean has unit response up to a uniform error.
Below the band the response is a bounded function of dimension. -/

noncomputable section
namespace CondensedCrown.Joint
open CondensedApex.Projection Finset Module

variable {q a c l b K : ℕ} [Fact q.Prime]
    {Y : Type} [AddCommGroup Y] [Fintype Y] [Module (ZMod q) Y]

theorem table (hq : 3 ≤ q) (hb : finrank (ZMod q) Y = b) (hc : c ≤ l) (hK : 0 < K) :
    Contract q Y a c l b K := by
  let P := fun u => Classical.choose (simultaneous l u hq hb hK)
  let p := fun i j => prob q i j
  have hp : ∀ i j, 0 ≤ p i j ∧ p i j ≤ 1 := fun i j => prob_bounds q i j
  obtain ⟨w,hw,hs,he⟩ := descend (p := p) hp (fun _ => prob_ge hq le_rfl)
    (fun _ _ h => prob_zero q h) (l+1) a c (by omega)
  let C := fun k => ∑ u ∈ Icc a c, w u * p k u
  have ht : ∑ u ∈ Icc a c, |w u| ≤ 3^(l+1) := by linarith only [hs]
  refine ⟨P,w,C,?_,fun k => (transform_bound (p := p) hp w (Icc a c) k).trans ht,he,?_,?_⟩
  · intro u
    by_cases hu : u ∈ Icc a c
    · exact (single_le_sum (f := fun u => |w u|) (fun i _ => abs_nonneg _) hu).trans ht
    rw [hw u hu,abs_zero]
    positivity
  · intro k hk
    exact sum_eq_zero fun u hu => by unfold p; rw [prob_zero q ((mem_Icc.mp hu).2.trans_lt hk),mul_zero]
  intro V _ _ _ A hA
  let D := ((↑(l*b+l+1:ℕ):ℝ)*q+2)/K
  unfold C
  rw [sum_mul, ← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ u ∈ Icc a c, |w u| * D := by
      refine sum_le_sum fun u _ => ?_
      rw [mul_assoc, ← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left
        (Classical.choose_spec (simultaneous l u hq hb hK) A hA) (abs_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right ht (by positivity)

end CondensedCrown.Joint
