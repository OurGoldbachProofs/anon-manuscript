import AlgebraicLifting.LogConcave.Pair

/-! Right continuity of the polarization along independent Minkowski rays,
including rays starting at lower-dimensional sets. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.LogConcave

open MeasureTheory Filter Topology Finset MixedVolume AlgebraicLifting.Convex Function
open scoped Pointwise
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P Q R X Y Z : Set (ι → ℝ)} {i j : ι}


theorem volume_right (p : Body P) (q : Body Q) :
    Tendsto (fun t : ℝ => volume.real (P + t • Q)) (𝓝[>] 0) (𝓝 (volume.real P)) := by
  let m := Fintype.card ι
  let f := fun t : ℝ => (∑ k ∈ range (m+1),
    (m.choose k : ℝ) * t^k * mixedCoeff P Q k) / (m.factorial : ℝ)
  have he (t : ℝ) (ht : 0 ≤ t) : f t = volume.real (P + t • Q) := by
    unfold f m
    rw [← volume_polynomial p q ht, mul_div_cancel_left₀ _ (by positivity)]
  have h0 := he 0 le_rfl
  rw [Set.zero_smul_set q.ne, add_zero] at h0
  have hc : Continuous f := by unfold f; fun_prop
  rw [← h0]
  refine (hc.continuousWithinAt.tendsto).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact he t (le_of_lt ht)

theorem mixed_right (S T : ι → Set (ι → ℝ)) (s : ∀ k, Body (S k)) (t : ∀ k, Body (T k)) :
    Tendsto (fun a : ℝ => mixedVolume (fun k => S k + a • T k))
      (𝓝[>] 0) (𝓝 (mixedVolume S)) := by
  simp only [mixedVolume, sum_add_distrib, ← smul_sum]
  exact tendsto_finsetSum _ fun u _ =>
    tendsto_const_nhds.mul (volume_right (Body.sum S s u) (Body.sum T t u))

theorem form_right (i j : ι) (r : Body R) (z : Body Z) (p : Body P) (q : Body Q) :
    Tendsto (fun a : ℝ => form i j (R + a • Z) P Q)
      (𝓝[>] 0) (𝓝 (form i j R P Q)) := by
  let S := update (update (fun _ : ι => R) j Q) i P
  let T := update (update (fun _ : ι => Z) j 0) i 0
  refine (mixed_right S T (update_body (update_body (fun _ => r) j q) i p)
    (update_body (update_body (fun _ => z) j Body.zero) i Body.zero)).congr' ?_
  apply Eventually.of_forall
  intro a
  unfold form pair
  apply congrArg (mixedVolume (ι := ι))
  funext k
  by_cases hi : k = i
  · simp [S, T, hi]
  simp only [S, T, update_of_ne hi]
  by_cases hj : k = j <;> simp [hj]

end AlgebraicLifting.LogConcave
