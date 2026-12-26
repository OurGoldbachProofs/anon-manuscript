import TwistCompatibility.Genus2.PadicGeneral.TreeSamples

noncomputable section
namespace TwistCompatibility.Genus2.PadicGeneral.Sampling

open Elliptic.Odd Local.Topology
open scoped Classical
local notation "SC" => Elliptic.Odd.Class
variable {p : ℕ} [Fact p.Prime] {r : Fin 5 → ℚ_[p]} {d x : ℚ_[p]} {z : Fin 5 → SC}

attribute [local irreducible] tests

theorem deep (hp : p ≠ 2) (hr : Function.Injective r) (hx : Factors r d x z)
    (i : Fin 5) (hi : x ≠ r i) (hn : high r < (x-r i).valuation) :
    Factors r d (r i) z := by
  refine ⟨hx.1,fun j hj => ?_⟩
  have hne := fun h => hj (congrArg r h)
  have h := valuation_order (sub_ne_zero.mpr (hr.ne (Ne.symm hne))) (sub_ne_zero.mpr hi)
    (lt_of_le_of_lt (Finset.le_max' _ _ (in_distances r (Ne.symm hne))) hn)
  have hu := small_left hp h
  rw [sub_sub_sub_cancel_right,neg_sub] at hu
  rw [hx.2 j (fun he => ne_norm h (congrArg (· - r i) he)),hu]

theorem exterior (hp : p ≠ 2) (hr : Function.Injective r) (hx : Factors r d x z)
    (i : Fin 5) (hi : x ≠ r i) (hn : (x-r i).valuation < low r) : z = 0 := by
  have h (j : Fin 5) : z j = cl d + cl (x-r i) := by
    by_cases he : j = i
    · rw [he,hx.2 i hi]
    have hl := valuation_order (sub_ne_zero.mpr hi) (sub_ne_zero.mpr (hr.ne he))
      (lt_of_lt_of_le hn (Finset.min'_le _ _ (in_distances r he)))
    have hu := dominates hp hl
    rw [sub_sub_sub_cancel_right] at hu
    rw [hx.2 j (fun e => ne_norm hl (congrArg (· - r i) e.symm)),hu]
  have hz := hx.1
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,h,twice] at hz
  exact funext fun j => (h j).trans hz

/-- At intermediate depths a single residue digit represents the entire marked tree. -/
theorem intermediate (hp : p ≠ 2) (hx : Factors r d x z) (i : Fin 5)
    (hm : ∀ j, ‖x-r i‖ ≤ ‖x-r j‖) (hi : x ≠ r i)
    (hn : (x-r i).valuation ∈ Finset.Icc (low r) (high r)) :
    ∃ y ∈ tests r, Factors r d y z ∧ clusterCuts (marked r x) = clusterCuts (marked r y) ∧
      Tree (clusterCuts (marked r y)) := by
  obtain ⟨y,hy,e⟩ := digit_sample i hm hi hn
  exact ⟨y,hy,nearby hp hx e,same_tree e⟩

theorem sample (hp : p ≠ 2) (hr : Function.Injective r) (hx : Factors r d x z) :
    z = 0 ∨ ∃ y ∈ tests r, Factors r d y z := by
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ (fun j => ‖x-r j‖)
    Finset.univ_nonempty
  have ht : r i ∈ tests r := by
    simp only [tests,Finset.mem_union,Finset.mem_image]
    exact Or.inl ⟨i,Finset.mem_univ i,rfl⟩
  by_cases he : x = r i
  · subst x
    exact .inr ⟨_,ht,hx⟩
  by_cases hl : (x-r i).valuation < low r
  · exact .inl (exterior hp hr hx i he hl)
  by_cases he' : high r < (x-r i).valuation
  · exact .inr ⟨_,ht,deep hp hr hx i he he'⟩
  obtain ⟨y,hy,h,_⟩ := intermediate hp hx i (fun j => hi j (Finset.mem_univ _)) he
    (Finset.mem_Icc.mpr ⟨le_of_not_gt hl,le_of_not_gt he'⟩)
  exact .inr ⟨_,hy,h⟩

/-- The filter tests the five square classes, including the replaced entry at a root. -/
def generators (r : Fin 5 → ℚ_[p]) (d : ℚ_[p]) : Finset (Fin 5 → SC) :=
  ((tests r).filter (fun x => ∑ i, kummer r d x i = 0)).image (kummer r d)

attribute [local irreducible] generators

theorem mem_generators (hr : Function.Injective r) :
    z ∈ generators r d ↔ ∃ x ∈ tests r, Factors r d x z := by
  simp only [generators,Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro ⟨x,⟨hx,h⟩,rfl⟩
    refine ⟨x,hx,h,fun i hi => ?_⟩
    rw [kummer,ite_eq_right hi]
  rintro ⟨x,hx,h⟩
  have e := unique hr h
  exact ⟨x,⟨hx,by rw [← e]; exact h.1⟩,e.symm⟩

theorem point_test (hp : p ≠ 2) (hr : Function.Injective r) :
    z = 0 ∨ z ∈ rows r d ↔ z = 0 ∨ z ∈ generators r d := by
  rw [rows_iff hp,mem_generators hr]
  constructor
  · rintro (h|⟨_,h⟩)
    · exact .inl h
    exact sample hp hr h
  exact Or.imp_right fun ⟨x,_,h⟩ => ⟨x,h⟩

/-- Exact span, for every collision tree and both parities of the leading coefficient. -/
theorem exact_span (hp : p ≠ 2) (hr : Function.Injective r) (d : ℚ_[p]) :
    image r d = Submodule.span (ZMod 2) (generators r d : Set (Fin 5 → SC)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro z hz
    rcases (point_test hp hr).mp (.inr hz) with rfl | h
    · exact Submodule.zero_mem _
    exact Submodule.subset_span (show z ∈ (generators r d : Set (Fin 5 → SC)) from h)
  apply Submodule.span_le.mpr
  intro z hz
  rcases (point_test hp hr).mpr (.inr hz) with rfl | h
  · exact Submodule.zero_mem _
  exact Submodule.subset_span h

end TwistCompatibility.Genus2.PadicGeneral.Sampling
