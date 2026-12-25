import CondensedAnalytic.LiquidTheory.TracePairs
import CondensedAnalytic.LiquidTheory.CapPowers

/-! Sharp concave-moment bound for Hilbert operators. Only finite
truncations are integrated. Passage to an infinite presentation uses
Lipschitz continuity of each approximation number. -/
noncomputable section
open Module Submodule InnerProductSpace Finset
open scoped RealInnerProductSpace
namespace CondensedAnalytic.LiquidTheory.Approx
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {T : E →L[ℝ] F} {n : ℕ} {t : ℝ}
open Spectrum Filter
variable {p a : ℝ} {φ : ℕ → E →L[ℝ] ℝ} {y : ℕ → F}

theorem an_diff (T S : E →L[ℝ] F) (n : ℕ) : an T n - an S n ≤ ‖T-S‖ := by
  have h := an_add (T-S) S 0 n
  rwa [sub_add_cancel,zero_add,an_zero,← sub_le_iff_le_add] at h

theorem an_continuous (n : ℕ) : Continuous fun T : E →L[ℝ] F => an T n := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro S T
  rw [Real.dist_eq,dist_eq_norm,NNReal.coe_one,one_mul,abs_le]
  exact ⟨by linarith [an_diff T S n,norm_sub_rev S T],an_diff S T n⟩

theorem cap_bound (S : E →L[ℝ] F) {m : ℕ} (hr : Low S m)
    {M : ℝ} (hm : FrameBound (T-S) M) (ht : 0 ≤ t) (n : ℕ) :
    ∑ i ∈ range n, min (an T i) t ≤ m * t + M := by
  calc
    _ ≤ ∑ i ∈ range (m+n), min (an T i) t :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
        (fun i _ _ => le_min (an_nonneg _ _) ht)
    _ ≤ _ := by
      rw [sum_range_add]
      apply add_le_add
      · simpa only [sum_const,card_range,nsmul_eq_mul] using
          (sum_le_sum (s := range m) fun i _ => min_le_right (an T i) t)
      · exact (sum_le_sum fun j _ => (min_le_left _ _).trans (an_perturb T hr j)).trans
          (hm.partial n)

variable [CompleteSpace E]

theorem cap_partial (φ : ℕ → E →L[ℝ] ℝ) (y : ℕ → F) (s : Finset ℕ)
    (ht : 0 < t) (n : ℕ) :
    ∑ i ∈ range n, min (an (partialSum φ y s) i) t ≤ ∑ i ∈ s, min (size φ y i) t := by
  let a := s.filter (fun i => t < size φ y i)
  let b := s.filter (fun i => ¬ t < size φ y i)
  have he : partialSum φ y s - partialSum φ y a = partialSum φ y b := by
    rw [sub_eq_iff_eq_add,add_comm]
    exact (sum_filter_add_sum_filter_not s _ (atoms φ y)).symm
  have hm : FrameBound (partialSum φ y s - partialSum φ y a) (∑ i ∈ b, size φ y i) := by
    rw [he]
    exact finite_pair _ _ _
  apply (cap_bound _ (low_sum φ y a) hm ht.le n).trans
  have hf : ∑ i ∈ s, min (size φ y i) t = ∑ i ∈ a, min (size φ y i) t +
      ∑ i ∈ b, min (size φ y i) t := (sum_filter_add_sum_filter_not s _ _).symm
  rw [hf]
  apply add_le_add
  · rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun i hi => le_min (mem_filter.mp hi).2.le le_rfl
  · exact sum_le_sum fun i hi => le_min le_rfl (le_of_not_gt (mem_filter.mp hi).2)

theorem finite_schatten (φ : ℕ → E →L[ℝ] ℝ) (y : ℕ → F) (s : Finset ℕ) (n : ℕ)
    (hp : 0 < p) (hl : p ≤ 1) :
    ∑ i ∈ range n, an (partialSum φ y s) i ^ p ≤ ∑ i ∈ s, size φ y i ^ p := by
  rcases hl.eq_or_lt with e|hl
  · subst p
    simpa only [Real.rpow_one] using (finite_pair φ y s).partial n
  exact cap_transfer hp hl (an_nonneg _) (size_nn _ _) (fun _ ht => cap_partial _ _ _ ht n)

theorem schatten (h : HasSum (atoms φ y) T) (hp : 0 < p) (hl : p ≤ 1)
    (hs : Moment (size φ y) p) :
    Moment (an T) p ∧ ∑' i, an T i ^ p ≤ ∑' i, size φ y i ^ p := by
  have hh (n : ℕ) : ∑ i ∈ range n, an T i ^ p ≤ ∑' i, size φ y i ^ p := by
    have hc : Continuous fun U : E →L[ℝ] F => ∑ i ∈ range n, an U i ^ p :=
      continuous_finsetSum _ fun i _ => (Real.continuous_rpow_const hp.le).comp (an_continuous i)
    exact le_of_tendsto_of_tendsto ((hc.tendsto T).comp h) (Summable.hasSum hs)
      (Eventually.of_forall fun s => finite_schatten _ _ s n hp hl)
  have he (i) := Real.rpow_nonneg (an_nonneg T i) p
  exact ⟨summable_of_sum_range_le he hh, Real.tsum_le_of_sum_range_le he hh⟩

theorem hilbert_liquid [CompleteSpace F] (ha : a ≤ 1) :
    LiquidExpansion T a ↔ Liquid (an T) a := by
  refine ⟨?_,liquid_of_an ha⟩
  rintro ⟨φ,y,h,p,hp,hl,hs⟩
  exact ⟨p,hp,hl,(schatten h hp (hl.le.trans ha) hs).1⟩

end CondensedAnalytic.LiquidTheory.Approx
