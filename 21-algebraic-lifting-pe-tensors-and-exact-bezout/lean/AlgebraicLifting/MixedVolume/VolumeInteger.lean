import AlgebraicLifting.MixedVolume.VolumeDifference

/-! # Discreteness of the mixed coefficient

If a mixed difference is eventually natural and nondecreasing in each
coordinate, every eventual value is bounded by the volume. Averaging
again with the floor of that bound gives equality.
-/

noncomputable section
namespace AlgebraicLifting.MixedVolume
open Filter Finset
variable {ι : Type}

theorem step_monotone (a : ι →₀ ℕ) (d : (ι →₀ ℕ) → ℕ)
    (hm : ∀ n ≥ a, ∀ i, d n ≤ d (n + step i)) {n m : ι →₀ ℕ} (hn : a ≤ n) (hle : n ≤ m) :
    d n ≤ d m := by
  have aux (u : ι →₀ ℕ) : ∀ x ≥ a, d x ≤ d (x+u) := by
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv =>
      intro x hx
      rw [← add_assoc]
      exact (hu x hx).trans (hv _ (hx.trans le_self_add))
    | single i b =>
      intro x hx
      induction b with
      | zero => simp
      | succ b ih =>
        rw [Finsupp.single_add, ← add_assoc]
        exact ih.trans (hm _ (hx.trans le_self_add) i)
  simpa only [add_tsub_cancel_of_le hle] using aux (m-n) n hn

theorem diffAt_neg (u : ι → ι →₀ ℕ) (s : Finset ι) (H : (ι →₀ ℕ) → ℝ) (a : ι →₀ ℕ) :
    diffAt u s (fun n => -H n) a = -diffAt u s H a := by
  simp only [diffAt, mul_neg, sum_neg_distrib]

variable [Fintype ι] (P : ι → Poly ι) (B : Set (ι → ℝ))

theorem mv_le_of_diff (hc : IsCompact B) (hb : ∃ x, embed x ∈ B)
    (a : ι →₀ ℕ) (c : ℝ)
    (h : ∀ n ≥ a, diff univ (fun k => (latticeCount (cell P B k) : ℝ)) n ≤ c) :
    mixedVolume (fun i => (P i).body) ≤ c := by
  refine le_of_tendsto (diff_limit P B hc hb a) ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  apply (div_le_iff₀' (by positivity)).mpr
  let H := fun k => (latticeCount (cell P B k) : ℝ)
  have ht := diff_telescope univ (fun k => -H k) a (-c) (by
    intro n hn
    rw [diff, diffAt_neg]
    exact neg_le_neg (h n hn)) N
  rw [diffAt_neg, mul_neg, neg_le_neg_iff, card_univ] at ht
  exact ht

theorem mv_integer_of_diff (hc : IsCompact B) (hb : ∃ x, embed x ∈ B)
    (a : ι →₀ ℕ) (d : (ι →₀ ℕ) → ℕ)
    (he : ∀ n ≥ a, (d n : ℝ) = diff univ (fun k => (latticeCount (cell P B k) : ℝ)) n)
    (hm : ∀ n ≥ a, ∀ i, d n ≤ d (n + step i)) :
    ∃ c : ℕ, mixedVolume (fun i => (P i).body) = (c : ℝ) := by
  let M := mixedVolume (fun i => (P i).body)
  have hu (n) (hn : a ≤ n) : (d n : ℝ) ≤ M := by
    apply mv_of_diff P B hc hb n
    intro m hm'
    rw [← he m (hn.trans hm')]
    exact Nat.cast_le.mpr (step_monotone a d hm hn hm')
  refine ⟨⌊M⌋₊, le_antisymm ?_ (Nat.floor_le ((Nat.cast_nonneg _).trans (hu a le_rfl)))⟩
  apply mv_le_of_diff P B hc hb a
  intro n hn
  rw [← he n hn]
  exact Nat.cast_le.mpr (Nat.le_floor (hu n hn))

end AlgebraicLifting.MixedVolume
