import CondensedAnalytic.LiquidTheory.StripCompact

/-! The full row and column prices have summable total. -/
noncomputable section
open Finset
open scoped Classical
namespace CondensedAnalytic.LiquidTheory.Price
variable {a b x y z t P Q L : ℝ}
open Filter CondensedAnalytic.LiquidTheory.Spectrum
open scoped Topology
variable {u v x' y' : ℕ → ℝ} {P' : ℕ → ℕ → Bool}

def picked (f : ℕ → Bool) : Set ℕ := {j | f j}

def fullPrice (u v : ℕ → ℝ) (P : ℕ → ℕ → Bool) (i : ℕ) :=
  root (u i) * root (∑' j, (picked (P i)).indicator v j)

lemma price_nn (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (P : ℕ → ℕ → Bool) (i : ℕ) :
    0 ≤ fullPrice u v P i :=
  mul_nonneg (root_nn (hu _))
    (root_nn (tsum_nonneg fun j => Set.indicator_nonneg (fun i _ => hv i) j))

lemma horiz_limit (u : ℕ → ℝ) (h : Summable v) (P : ℕ → ℕ → Bool) (s : Finset ℕ) :
    Tendsto (fun n => horizontal u v s (range n) P) atTop (𝓝 (∑ i ∈ s, fullPrice u v P i)) := by
  refine tendsto_finsetSum _ fun i _ => Tendsto.const_mul _ (root_cont.continuousAt.tendsto.comp ?_)
  have he : (fun n => part v (range n) (P i)) = fun n =>
      ∑ j ∈ range n, (picked (P i)).indicator v j := by
    funext n
    refine sum_congr rfl fun j _ => ?_
    by_cases h : P i j = true <;> simp [picked,Set.indicator,h]
  rw [he]
  exact (h.indicator _).hasSum.tendsto_sum_nat

theorem joint_bound (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hs : Summable u) (ht : Summable v)
    (h : ∀ (s l : Finset ℕ), price u v s l P' ≤ L)
    (s t : Finset ℕ) :
    (∑ i ∈ s, fullPrice u v P' i) + (∑ j ∈ t, fullPrice v u (swap P') j) ≤ L := by
  obtain ⟨n,hn⟩ := s.exists_nat_subset_range
  obtain ⟨m,hm⟩ := t.exists_nat_subset_range
  refine le_of_tendsto ((horiz_limit u ht P' s).add (horiz_limit v hs (swap P') t)) ?_
  filter_upwards [eventually_ge_atTop n,eventually_ge_atTop m] with k hk hl
  exact (add_le_add (horizontal_le hu hv (hn.trans (range_mono hk)) Subset.rfl P')
    (horizontal_le hv hu (hm.trans (range_mono hl)) Subset.rfl (swap P'))).trans (h _ _)

theorem full_bound (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hs : Summable u) (ht : Summable v)
    (h : ∀ (s l : Finset ℕ), price u v s l P' ≤ L)
    (hx : ∀ i, 0 ≤ x' i) (hy : ∀ i, 0 ≤ y' i)
    (ex : ∀ i, x' i ≤ fullPrice u v P' i) (ey : ∀ i, y' i ≤ fullPrice v u (swap P') i) :
    Summable x' ∧ Summable y' ∧ (∑' i, x' i) + ∑' j, y' j ≤ L := by
  have hh (s t : Finset ℕ) : (∑ i ∈ s, x' i) + ∑ j ∈ t, y' j ≤ L :=
    (add_le_add (sum_le_sum fun i _ => ex i) (sum_le_sum fun i _ => ey i)).trans
      (joint_bound hu hv hs ht h s t)
  have h₁ := summable_of_sum_le (show 0 ≤ x' from hx) (c := L)
    (fun s => by simpa using hh s ∅)
  have h₂ := summable_of_sum_le (show 0 ≤ y' from hy) (c := L)
    (fun t => by simpa using hh ∅ t)
  exact ⟨h₁,h₂,le_of_tendsto (h₁.hasSum.tendsto_sum_nat.add h₂.hasSum.tendsto_sum_nat)
    (Eventually.of_forall fun _ => hh _ _)⟩

end CondensedAnalytic.LiquidTheory.Price
