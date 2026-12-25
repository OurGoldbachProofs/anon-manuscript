import AlgebraicLifting.MixedVolume.Minkowski
import AlgebraicLifting.MixedVolume.VolumeLimit

/-! # Discrete differences and telescoping

The difference operator permits independent step sizes. Increasing all
steps by an integer factor sums the unit differences over a box.
-/

noncomputable section
namespace AlgebraicLifting.MixedVolume
open scoped Pointwise
open MeasureTheory Filter Topology Finset
variable {ι : Type}

def diffAt (u : ι → ι →₀ ℕ) (s : Finset ι) (H : (ι →₀ ℕ) → ℝ) (n : ι →₀ ℕ) : ℝ :=
  ∑ t ∈ s.powerset, (-1 : ℝ) ^ (s.card - t.card) * H (n + ∑ i ∈ t, u i)

def diff (s : Finset ι) (H : (ι →₀ ℕ) → ℝ) (n : ι →₀ ℕ) : ℝ :=
  diffAt step s H n

@[simp] theorem diffAt_empty (u : ι → ι →₀ ℕ) (H : (ι →₀ ℕ) → ℝ) (n : ι →₀ ℕ) :
    diffAt u ∅ H n = H n := by simp [diffAt]

@[simp] theorem diff_empty (H : (ι →₀ ℕ) → ℝ) (n : ι →₀ ℕ) : diff ∅ H n = H n :=
  diffAt_empty _ _ _

theorem diffAt_insert [DecidableEq ι] {u : ι → ι →₀ ℕ} {s : Finset ι} {i : ι}
    {H : (ι →₀ ℕ) → ℝ} {n : ι →₀ ℕ} (hi : i ∉ s) :
    diffAt u (insert i s) H n = diffAt u s H (n + u i) - diffAt u s H n := by
  unfold diffAt
  rw [sum_powerset_insert hi, card_insert_of_notMem hi, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro t ht
  have ht' : t ⊆ s := mem_powerset.mp ht
  have hi' : i ∉ t := fun h => hi (ht' h)
  rw [card_insert_of_notMem hi', sum_insert hi', ← add_assoc, Nat.add_sub_add_right,
    show s.card + 1 - t.card = s.card - t.card + 1 by have := card_le_card ht'; omega,
    pow_succ]
  ring

theorem diff_insert [DecidableEq ι] {s : Finset ι} {i : ι} {H : (ι →₀ ℕ) → ℝ}
    {n : ι →₀ ℕ} (hi : i ∉ s) :
    diff (insert i s) H n = diff s H (n + step i) - diff s H n :=
  diffAt_insert hi

theorem diffAt_shift (u : ι → ι →₀ ℕ) (s : Finset ι) (H : (ι →₀ ℕ) → ℝ) (n b : ι →₀ ℕ) :
    diffAt u s (fun x => H (x + b) - H x) n =
      diffAt u s H (n + b) - diffAt u s H n := by
  unfold diffAt
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  dsimp only
  rw [add_right_comm n _ b, mul_sub]

/-- Replace unit increments by a box of side length `N`. -/
theorem diff_telescope (s : Finset ι) (H : (ι →₀ ℕ) → ℝ) (a : ι →₀ ℕ) (c : ℝ)
    (h : ∀ n ≥ a, c ≤ diff s H n) (N : ℕ) :
    (N : ℝ) ^ s.card * c ≤ diffAt (fun i => N • step i) s H a := by
  classical
  induction s using Finset.induction_on generalizing H a with
  | empty => simpa using h a le_rfl
  | @insert i s hi ih =>
    let u := fun j : ι => N • step j
    let F := fun k : ℕ => diffAt u s H (a + k • step i)
    have hstep (k : ℕ) : (N : ℝ) ^ s.card * c ≤ F (k+1) - F k := by
      have ht := ih (fun x => H (x + step i) - H x) (a + k • step i) (by
        intro n hn
        rw [diff, diffAt_shift]
        have hv := h n (le_trans le_self_add hn)
        rw [diff_insert hi] at hv
        exact hv)
      rw [diffAt_shift] at ht
      dsimp only [F, u]
      rw [succ_nsmul, ← add_assoc]
      exact ht
    have hsum := sum_le_sum (s := range N) (fun k _ => hstep k)
    rw [sum_const, card_range, nsmul_eq_mul, sum_range_sub] at hsum
    rw [diffAt_insert hi, card_insert_of_notMem hi, pow_succ', mul_assoc]
    simpa only [F, u, zero_smul, add_zero] using hsum

variable [Fintype ι] (P : ι → Poly ι)

theorem region_sum_step (s : Finset ι) :
    region P (∑ i ∈ s, step i) = ∑ i ∈ s, (P i).body := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, sum_empty, region]
    apply sum_eq_zero
    intro i _
    rw [Finsupp.zero_apply, Nat.cast_zero]
    exact Set.zero_smul_set (P i).nonempty
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, region_add, region_step, ih]

theorem cell_boundary (B : Set (ι → ℝ)) (a : ι →₀ ℕ) (N : ℕ) (s : Finset ι) :
    cell P B (a + ∑ i ∈ s, N • step i) = cell P B a + (N : ℝ) • ∑ i ∈ s, (P i).body := by
  rw [cell, region_add, ← add_assoc, ← region_sum_step, ← smul_sum, cell, region, region, region,
    smul_sum (r := (N : ℝ))]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Finsupp.nsmul_apply, smul_eq_mul, Nat.cast_mul, mul_smul]

theorem cell_has_lattice {B : Set (ι → ℝ)} (hb : ∃ x, embed x ∈ B) (a : ι →₀ ℕ) :
    ∃ x, embed x ∈ cell P B a := by
  classical
  obtain ⟨x, hx⟩ := hb
  choose v hv using fun i => (P i).ne
  let f := fun i => a i • (v i : ι → ℕ)
  have hf (i : ι) : embed (f i) ∈ (a i : ℝ) • (P i).body := by
    refine ⟨_, hull_mem (hv i), ?_⟩
    ext j
    simp [f, embed, nsmul_eq_mul]
  refine ⟨x + ∑ i, f i, ?_⟩
  rw [embed_add]
  apply Set.add_mem_add hx
  apply (Set.mem_finsetSum _ _ _).mpr
  refine ⟨fun i => embed (f i), fun {i} _ => hf i, ?_⟩
  ext j
  simp [embed]

omit [Fintype ι] in
theorem convex_body_sum (s : Finset ι) : Convex ℝ (∑ i ∈ s, (P i).body) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact convex_singleton _
  | @insert i s hi ih => rw [sum_insert hi]; exact (P i).conv.add ih

/-- The normalized boundary sum is a finite sum of lattice limits. -/
theorem diff_limit (B : Set (ι → ℝ)) (hc : IsCompact B)
    (hb : ∃ x, embed x ∈ B) (a : ι →₀ ℕ) :
    Tendsto (fun N : ℕ => diffAt (fun i => N • step i) univ
      (fun k => (latticeCount (cell P B k) : ℝ)) a / (N : ℝ)^Fintype.card ι)
      atTop (𝓝 (mixedVolume (fun i => (P i).body))) := by
  simp only [mixedVolume, diffAt, card_univ, sum_div, mul_div_assoc, cell_boundary]
  refine tendsto_finsetSum _ fun s _ => tendsto_const_nhds.mul ?_
  exact latticeLimit _ _ (cell_compact P hc a)
    (compact_sum _ (fun i => (P i).compact) s) (convex_body_sum P s)
    (cell_has_lattice P hb a)
    (fun _ hx => positive_sum _ (fun i => (P i).pos) s hx)

/-- Any uniform lower bound for the mixed first difference in high
multidegrees is a lower bound for the mixed volume. -/
theorem mv_of_diff (B : Set (ι → ℝ)) (hc : IsCompact B) (hb : ∃ x, embed x ∈ B)
    (a : ι →₀ ℕ) (c : ℝ)
    (h : ∀ n ≥ a, c ≤ diff univ (fun k => (latticeCount (cell P B k) : ℝ)) n) :
    c ≤ mixedVolume (fun i => (P i).body) := by
  refine ge_of_tendsto (diff_limit P B hc hb a) ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  apply (le_div_iff₀' (by positivity)).mpr
  simpa only [card_univ] using diff_telescope _ _ _ _ h N

end AlgebraicLifting.MixedVolume
