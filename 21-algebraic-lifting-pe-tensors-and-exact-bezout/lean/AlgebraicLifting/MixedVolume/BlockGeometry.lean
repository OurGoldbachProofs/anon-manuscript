import AlgebraicLifting.MixedVolume.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.TotallyBounded

/-! # Products of coordinate simplices

An arbitrary function labels the variables by their blocks.
Blocks may be empty and all degree bounds may vanish. The Minkowski
identity uses a separate proportional split in each block. -/

noncomputable section
namespace AlgebraicLifting.MixedVolume
open Finset
open scoped Pointwise
variable {ι β : Type} [Fintype ι] [DecidableEq β]

def blockPoly (τ : ι → β) (d : β → ℕ) : Set (ι → ℝ) :=
  {x | 0 ≤ x ∧ ∀ j, ∑ i : {i // τ i = j}, x i ≤ (d j : ℝ)}

theorem zero_mem_blockPoly (τ : ι → β) (d : β → ℕ) : 0 ∈ blockPoly τ d :=
  ⟨le_rfl, fun _ => by simp⟩

theorem blockPoly_convex (τ : ι → β) (d : β → ℕ) : Convex ℝ (blockPoly τ d) := by
  intro x hx y hy a b ha hb hab
  refine ⟨add_nonneg (smul_nonneg ha hx.1) (smul_nonneg hb hy.1), fun j => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hx.2 j) ha)
    (mul_le_mul_of_nonneg_left (hy.2 j) hb)).trans_eq (by rw [← add_mul, hab, one_mul])

theorem blockPoly_le {τ : ι → β} {d : β → ℕ} {x : ι → ℝ} (hx : x ∈ blockPoly τ d)
    (i : ι) : x i ≤ (d (τ i) : ℝ) :=
  (single_le_sum (f := fun k : {k // τ k = τ i} => x k) (fun k _ => hx.1 k)
    (mem_univ ⟨i, rfl⟩)).trans (hx.2 _)

theorem blockPoly_zero (τ : ι → β) : blockPoly τ 0 = 0 := by
  ext x
  rw [Set.mem_zero]
  exact ⟨fun hx => le_antisymm (fun i => by simpa using blockPoly_le hx i) hx.1,
    fun h => h.symm ▸ zero_mem_blockPoly τ 0⟩

theorem blockPoly_project {τ : ι → β} {D d : β → ℕ} {x : ι → ℝ}
    (hx : x ∈ blockPoly τ D) :
    (fun i => (d (τ i) : ℝ) / D (τ i) * x i) ∈ blockPoly τ d := by
  refine ⟨fun i => mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (hx.1 i), fun j => ?_⟩
  have he (i : {i // τ i = j}) : τ i = j := i.property
  simp only [he, ← mul_sum]
  by_cases h : D j = 0
  · simp [h]
  have hn : (D j : ℝ) ≠ 0 := by exact_mod_cast h
  exact (mul_le_mul_of_nonneg_left (hx.2 j) (by positivity : 0 ≤ (d j : ℝ) / D j)).trans_eq
    (div_mul_cancel₀ _ hn)

theorem blockPoly_add (τ : ι → β) (d e : β → ℕ) :
    blockPoly τ d + blockPoly τ e = blockPoly τ (d + e) := by
  ext x
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    refine ⟨add_nonneg hy.1 hz.1, fun j => ?_⟩
    simp only [Pi.add_apply, Nat.cast_add, sum_add_distrib]
    exact add_le_add (hy.2 j) (hz.2 j)
  intro hx
  refine ⟨_, blockPoly_project (d := d) hx, _, blockPoly_project (d := e) hx, ?_⟩
  funext i
  by_cases h : (d + e) (τ i) = 0
  · have hz := le_antisymm (show x i ≤ 0 by simpa [h] using blockPoly_le hx i) (hx.1 i)
    simp [hz]
  have hn : ((d + e) (τ i) : ℝ) ≠ 0 := by exact_mod_cast h
  simp only [Pi.add_apply, ← add_mul, ← add_div, ← Nat.cast_add]
  rw [Pi.add_apply] at hn
  rw [div_self hn, one_mul]

theorem blockPoly_sum (τ : ι → β) (d : ι → β → ℕ) (s : Finset ι) :
    (∑ i ∈ s, blockPoly τ (d i)) = blockPoly τ (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, blockPoly_zero]
  | @insert i s hi ih => rw [sum_insert hi, ih, sum_insert hi, blockPoly_add]

variable [DecidableEq ι]

theorem blockSingle_vertex (τ : ι → β) (i : ι) (n : ℕ) :
    embed (Pi.single i n) ∈ blockPoly τ (Pi.single (τ i) n) := by
  refine ⟨fun k => Nat.cast_nonneg _, fun j => ?_⟩
  by_cases h : τ i = j
  · subst j
    rw [sum_eq_single (⟨i, rfl⟩ : {k // τ k = τ i})]
    · simp [embed]
    · intro k _ hk
      have hne : k.val ≠ i := fun h => hk (Subtype.ext h)
      simp [embed, Pi.single_eq_of_ne hne]
    · simp
  · rw [sum_eq_zero]
    · exact Nat.cast_nonneg _
    intro k _
    have hne : k.val ≠ i := fun he => h ((congrArg τ he.symm).trans k.property)
    simp [embed, Pi.single_eq_of_ne hne]

variable [Fintype β]

/-- The simplex in a single block is the hull of the origin and the
dilated standard vectors of that block. -/
theorem blockSingle_hull (τ : ι → β) (j : β) (n : ℕ) :
    blockPoly τ (Pi.single j n) =
      hull (insert 0 ((univ.filter (fun i => τ i = j)).image (fun i => Pi.single i n))) := by
  let V := insert 0 ((univ.filter (fun i => τ i = j)).image (fun i => Pi.single i n))
  have hzero : embed (0 : ι → ℕ) = 0 := by ext; simp [embed]
  have hmem {a : ι → ℕ} (ha : a ∈ V) : embed a ∈ hull V :=
    subset_convexHull ℝ _ ⟨a, ha, rfl⟩
  have hzero' : (0 : ι → ℝ) ∈ hull V := hzero ▸ hmem (mem_insert_self ..)
  apply Set.Subset.antisymm
  · intro x hx
    by_cases hn : n = 0
    · rw [hn, Pi.single_zero, blockPoly_zero, Set.mem_zero] at hx
      exact hx ▸ hzero'
    have hsum : ∑ i, x i ≤ (n : ℝ) := by
      rw [← Fintype.sum_fiberwise τ x]
      refine (sum_le_sum fun k _ => hx.2 k).trans_eq ?_
      rw [← Nat.cast_sum, sum_pi_single', ite_eq_left (mem_univ _)]
    have hpos : 0 < (n : ℝ) := by positivity
    let w : Option ι → ℝ := fun i => Option.elim i (1 - ∑ k, x k / n) (fun k => x k / n)
    let v : Option ι → ι → ℝ := fun i => Option.elim i 0
      (fun k => if τ k = j then embed (Pi.single k n) else 0)
    have hw (i : Option ι) (_ : i ∈ univ) : 0 ≤ w i := by
      cases i with
      | none =>
        change 0 ≤ 1 - ∑ k, x k / n
        rw [sub_nonneg, ← sum_div, div_le_iff₀ hpos, one_mul]
        exact hsum
      | some k => exact div_nonneg (hx.1 k) hpos.le
    have hw' : ∑ i, w i = 1 := by rw [Fintype.sum_option]; exact sub_add_cancel _ _
    have hv (i : Option ι) (_ : i ∈ univ) : v i ∈ hull V := by
      cases i with
      | none => exact hzero'
      | some k =>
        change (if τ k = j then embed (Pi.single k n) else 0) ∈ hull V
        split_ifs with h
        · exact hmem (mem_insert_of_mem (mem_image.mpr ⟨k, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩))
        · exact hzero'
    have he : (∑ i, w i • v i) = x := by
      rw [Fintype.sum_option]
      change _ • (0 : ι → ℝ) + _ = _
      rw [smul_zero, zero_add]
      funext i
      rw [Finset.sum_apply i univ (fun k => w (some k) • v (some k)), sum_eq_single i]
      · by_cases h : τ i = j
        · simp [w, v, h, embed, div_mul_cancel₀ _ hpos.ne']
        · have hz := le_antisymm (show x i ≤ 0 by
            simpa [Pi.single_eq_of_ne h] using blockPoly_le hx i) (hx.1 i)
          simp [w, hz]
      · intro k _ hk
        by_cases h : τ k = j <;> simp [v, h, embed, Pi.single_eq_of_ne (Ne.symm hk)]
      · simp
    exact he ▸ (convex_convexHull ℝ _).sum_mem hw hw' hv
  · refine convexHull_min ?_ (blockPoly_convex _ _)
    rintro _ ⟨x, hx, rfl⟩
    rcases mem_insert.mp hx with rfl | hx
    · rw [hzero]; exact zero_mem_blockPoly _ _
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    rw [← (mem_filter.mp hi).2]
    exact blockSingle_vertex _ _ _

omit [DecidableEq ι] in
theorem blockVertices_add (U V : Finset (ι → ℕ)) :
    hull U + hull V = hull (U + V) := by
  unfold hull
  rw [← convexHull_add]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨u + v, mem_add.mpr ⟨u, hu, v, hv, rfl⟩, by ext; simp [embed]⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hw
    exact ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, by ext; simp [embed]⟩

omit [DecidableEq ι] in
/-- A product of coordinate simplices is a lattice polytope. -/
theorem blockPoly_hull (τ : ι → β) (d : β → ℕ) :
    ∃ V : Finset (ι → ℕ), 0 ∈ V ∧ blockPoly τ d = hull V := by
  classical
  have h (s : Finset β) :
      ∃ V : Finset (ι → ℕ), 0 ∈ V ∧ blockPoly τ (∑ j ∈ s, Pi.single j (d j)) = hull V := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨{0}, mem_singleton_self _, ?_⟩
      rw [sum_empty, blockPoly_zero, hull, coe_singleton, Set.image_singleton,
        convexHull_singleton]
      have hz : embed (0 : ι → ℕ) = 0 := by ext; simp [embed]
      rw [hz]
      rfl
    | @insert j s hj ih =>
      obtain ⟨V, hv, he⟩ := ih
      let U := insert 0 ((univ.filter (fun i => τ i = j)).image (fun i => Pi.single i (d j)))
      refine ⟨U + V, mem_add.mpr ⟨0, mem_insert_self .., 0, hv, zero_add _⟩, ?_⟩
      rw [sum_insert hj, ← blockPoly_add, blockSingle_hull, he, blockVertices_add]
  have hd : (∑ j, Pi.single j (d j)) = d := by
    funext j
    rw [Finset.sum_apply j univ (fun k => (Pi.single k (d k) : β → ℕ)),
      Fintype.sum_pi_single]
  simpa only [hd] using h univ

omit [DecidableEq ι] in
theorem blockPoly_compact (τ : ι → β) (d : β → ℕ) : IsCompact (blockPoly τ d) := by
  obtain ⟨V, _, he⟩ := blockPoly_hull τ d
  rw [he]
  exact (V.finite_toSet.image embed).isCompact_convexHull ℝ

end AlgebraicLifting.MixedVolume
