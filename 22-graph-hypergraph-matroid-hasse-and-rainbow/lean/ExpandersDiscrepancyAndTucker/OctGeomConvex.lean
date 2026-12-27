module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.Radon
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp

/-! Finite-dimensional convexity and the simplex obstruction to a smaller Helly number. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ExpandersDiscrepancyAndTucker.Oct
open Finset Module

section Convexity
variable {E ι : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

theorem radon [Fintype ι] (p : ι → E) (h : Fintype.card ι = finrank ℝ E + 2) :
    ∃ I : Set ι, I.Nonempty ∧ Iᶜ.Nonempty ∧
      (convexHull ℝ (p '' I) ∩ convexHull ℝ (p '' Iᶜ)).Nonempty := by
  obtain ⟨I, x, hx, hy⟩ := Convex.radon_partition
    ((finrank_vectorSpan_le_iff_not_affineIndependent ℝ p h).mp (Submodule.finrank_le _))
  refine ⟨I, ?_, ?_, x, hx, hy⟩
  · exact Set.image_nonempty.mp (convexHull_nonempty_iff.mp ⟨x, hx⟩)
  · exact Set.image_nonempty.mp (convexHull_nonempty_iff.mp ⟨x, hy⟩)

theorem caratheodory {S : Set E} {x : E} (hx : x ∈ convexHull ℝ S) :
    ∃ t : Finset E, (t : Set E) ⊆ S ∧ t.card ≤ finrank ℝ E + 1 ∧
      x ∈ convexHull ℝ (t : Set E) := by
  rw [convexHull_eq_union] at hx
  simp only [Set.mem_iUnion, exists_prop] at hx
  obtain ⟨t, hts, ha, ht⟩ := hx
  refine ⟨t, hts, ?_, ht⟩
  have hc := ha.card_le_finrank_succ.trans (Nat.succ_le_succ (Submodule.finrank_le _))
  simpa using hc

theorem helly [Fintype ι] (F : ι → Set E) (hc : finrank ℝ E + 1 ≤ Fintype.card ι)
    (hf : ∀ i, Convex ℝ (F i))
    (hh : ∀ I : Finset ι, I.card = finrank ℝ E + 1 → ∃ x, ∀ i ∈ I, x ∈ F i) :
    ∃ x, ∀ i, x ∈ F i := by
  have hm : (⋂ i ∈ (univ : Finset ι), F i).Nonempty := by
    refine Convex.helly_theorem (𝕜 := ℝ) (by simpa using hc) (fun i _ => hf i) ?_
    intro I _ hI
    obtain ⟨x, hx⟩ := hh I hI
    exact ⟨x, by simpa using hx⟩
  obtain ⟨x, hx⟩ := hm
  exact ⟨x, by simpa using hx⟩

end Convexity

variable {d : ℕ}

/-- The d coordinate facets are indexed by some i, and the remaining
facet by none. The latter lies on the hyperplane of coordinate sum one. -/
def simplexFacet (j : Option (Fin d)) : Set (Fin d → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) ≤ 1 ∧
    match j with
    | some i => x i = 0
    | none => (∑ i, x i) = 1}

theorem simplexFacet_convex (j : Option (Fin d)) : Convex ℝ (simplexFacet j) := by
  rintro x ⟨hx, hs, hj⟩ y ⟨hy, ht, hk⟩ a b ha hb hab
  have he : (∑ i, (a • x + b • y) i) = a * (∑ i, x i) + b * (∑ i, y i) := by
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, mul_sum]
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i)), ?_, ?_⟩
  · rw [he]
    nlinarith
  · cases j with
    | some i =>
      change x i = 0 at hj
      change y i = 0 at hk
      simp [hj, hk]
    | none =>
      change (∑ i, x i) = 1 at hj
      change (∑ i, y i) = 1 at hk
      change (∑ i, (a • x + b • y) i) = 1
      rw [he, hj, hk, mul_one, mul_one, hab]

def simplexVertex (j : Option (Fin d)) : Fin d → ℝ :=
  fun i => if some i = j then 1 else 0

theorem simplexVertex_mem {i j : Option (Fin d)} (hne : i ≠ j) :
    simplexVertex j ∈ simplexFacet i := by
  cases i <;> cases j <;> simp_all [simplexVertex, simplexFacet]
  all_goals intro x; split <;> norm_num

/-- Every family of at most d facets meets, while the total intersection is empty. -/
theorem simplex_wall (d : ℕ) :
    (∀ j : Option (Fin d), Convex ℝ (simplexFacet j)) ∧
    (∀ I : Finset (Option (Fin d)), I.card ≤ d → ∃ x, ∀ i ∈ I, x ∈ simplexFacet i) ∧
    ¬ ∃ x, ∀ i : Option (Fin d), x ∈ simplexFacet i := by
  refine ⟨simplexFacet_convex, ?_, ?_⟩
  · intro I hI
    obtain ⟨j, _, hj⟩ := exists_mem_notMem_of_card_lt_card
      (show I.card < (univ : Finset (Option (Fin d))).card by simpa)
    exact ⟨simplexVertex j, fun _ hi => simplexVertex_mem (by rintro rfl; contradiction)⟩
  · rintro ⟨x, hx⟩
    have h0 : ∀ i, x i = 0 := fun i => (hx (some i)).2.2
    have h1 : (∑ i, x i) = 1 := (hx none).2.2
    simp [h0] at h1

end ExpandersDiscrepancyAndTucker.Oct
