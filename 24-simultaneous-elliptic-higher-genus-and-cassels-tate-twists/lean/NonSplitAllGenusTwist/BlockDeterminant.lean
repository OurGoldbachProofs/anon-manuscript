import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Collect the mixed row determinants by the set of *places*, not row multiplicities. -/
namespace NonSplitAllGenusTwist.Block
open Finset Matrix
abbrev F := ZMod 2
theorem detect {P : Type} (c : Finset P → F) :
    (∃ T : Finset P, (∑ U ∈ T.powerset, c U) ≠ 0) ↔ ∃ U, c U ≠ 0 := by
  constructor
  · rintro ⟨T,h⟩
    by_contra! e
    simp [e] at h
  · rintro ⟨T,h⟩
    obtain ⟨U, hU, hmin⟩ := exists_min_image (T.powerset.filter (fun s => c s ≠ 0))
      card ⟨T, mem_filter.mpr ⟨mem_powerset.mpr (by rfl),h⟩⟩
    obtain ⟨hu, hu'⟩ := mem_filter.mp hU
    refine ⟨U, ?_⟩
    rw [sum_eq_single U]
    · exact hu'
    · intro W hw hne
      by_contra hn
      have hs := mem_powerset.mp hw
      have lt := card_lt_card (show W ⊂ U from
        ⟨hs, fun hle => hne (Subset.antisymm hs hle)⟩)
      exact lt.not_ge (hmin W (mem_filter.mpr
        ⟨mem_powerset.mpr (hs.trans (mem_powerset.mp hu)),hn⟩))
    · simp

variable {P ι : Type} [DecidableEq P] [Fintype ι]

def rows (p : ι → P) (T : Finset P) : Finset ι := univ.filter (fun i => p i ∈ T)

theorem subset_rows (p : ι → P) (s : Finset ι) (T : Finset P) :
    s ⊆ rows p T ↔ s.image p ⊆ T := by
  simp [Finset.subset_iff, rows]

variable [DecidableEq ι]

def atLabel (p : ι → P) (A D : Matrix ι ι F) (T : Finset P) : Matrix ι ι F :=
  Matrix.of ((rows p T).piecewise (D + A) A)

def mixed (A D : Matrix ι ι F) (s : Finset ι) : F :=
  (Matrix.of (s.piecewise D A)).det

def coeff (p : ι → P) (A D : Matrix ι ι F) (U : Finset P) : F :=
  ∑ s : Finset ι with s.image p = U, mixed A D s

theorem expansion (p : ι → P) (A D : Matrix ι ι F) (T : Finset P) :
    (atLabel p A D T).det = ∑ U ∈ T.powerset, coeff p A D U := by
  have h : (atLabel p A D T).det =
      ∑ s ∈ (rows p T).powerset, mixed A D s :=
    (detRowAlternating (R := F) (n := ι)).toMultilinearMap.map_piecewise_add D A (rows p T)
  rw [h]
  have hs : ∀ s ∈ (rows p T).powerset, s.image p ∈ T.powerset :=
    fun s h => mem_powerset.mpr ((subset_rows p s T).mp (mem_powerset.mp h))
  rw [← sum_fiberwise_of_maps_to (g := fun s => s.image p) hs (mixed A D)]
  refine sum_congr rfl fun U hU => ?_
  unfold coeff
  congr 1
  ext s
  simp only [mem_filter, mem_powerset, mem_univ, true_and, subset_rows]
  exact and_iff_right_of_imp fun he => he.symm ▸ mem_powerset.mp hU

theorem full (p : ι → P) (A D : Matrix ι ι F) :
    (∃ T, (atLabel p A D T).det ≠ 0) ↔ ∃ U, coeff p A D U ≠ 0 := by
  simp_rw [expansion]
  exact detect _

noncomputable def nullity (A : Matrix ι ι F) := Module.finrank F (LinearMap.ker A.mulVecLin)

theorem nullity_zero (A : Matrix ι ι F) : nullity A = 0 ↔ A.det ≠ 0 := by
  rw [nullity, Submodule.finrank_eq_zero, Submodule.eq_bot_iff, Ne,
    ← Matrix.exists_mulVec_eq_zero_iff]
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  grind

theorem admissible (p : ι → P) (A D : Matrix ι ι F) :
    (∃ U, coeff p A D U ≠ 0) ↔ ∃ T, nullity (atLabel p A D T) = 0 := by
  simp_rw [nullity_zero]
  exact (full p A D).symm

end NonSplitAllGenusTwist.Block
