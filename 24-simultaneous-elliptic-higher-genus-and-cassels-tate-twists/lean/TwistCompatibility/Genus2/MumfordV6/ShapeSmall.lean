import TwistCompatibility.Genus2.MumfordV6.ShapeMetric

noncomputable section
namespace TwistCompatibility.Genus2.MumfordV6.Tree

open PadicGeneral PadicGeneral.Mumford Elliptic.Odd Module
local notation "I" => (Fin 5)
local notation "F" => ZMod 2

variable {p : ℕ} [Fact p.Prime] {r : Fin 5 → ℚ_[p]} {s t : Finset I}
variable {R S : ℝ} {i j a b : I}

theorem cluster_pair (hR : 0 < R) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b)
    (h : ‖r a-r b‖ < R) : 1 < (cluster r s R a).card :=
  Finset.one_lt_card.mpr ⟨a,cluster_mem ha hR,b,
    Finset.mem_filter.mpr ⟨hb,by rw [norm_sub_rev]; exact h⟩,hab⟩

theorem far_top (h : ∀ i j, ‖r i-r j‖ ≤ R) (hi : i ∈ cluster r Finset.univ R a)
    (hj : j ∉ cluster r Finset.univ R a) : ‖r i-r j‖ = R :=
  (h i j).antisymm (cluster_across hi hj (Finset.mem_univ _))

theorem pair_top (L : Method p) (hr : Function.Injective r) (hR : 0 < R)
    (h : ∀ i j, ‖r i-r j‖ ≤ R) (hm : ∀ i, (cluster r Finset.univ R i).card ≤ 2)
    (ha : (cluster r Finset.univ R a).card = 2) : Enough r := by
  let A := cluster r Finset.univ R a
  by_cases he : ∃ c ∉ A, ∃ d ∉ A, c ≠ d ∧ ‖r c-r d‖ < R
  · obtain ⟨c,hc,d,_,hcd,hlt⟩ := he
    have hb := (hm c).antisymm
      (cluster_pair hR (Finset.mem_univ _) (Finset.mem_univ _) hcd hlt)
    have hdis : Disjoint A (cluster r Finset.univ R c) :=
      cluster_disjoint (by rw [norm_sub_rev]; exact cluster_far hc (Finset.mem_univ _))
    apply via_two L hr ha hb hdis (le_refl R)
      (fun _ hi _ hj => cluster_near hi hj) (fun _ hi _ hj => cluster_near hi hj)
    · exact fun _ hi _ hj => far_top h hi (fun hj' => Finset.disjoint_left.mp hdis hj' hj)
    intro i hi j hj
    rcases Finset.mem_union.mp hi with h1 | h1
    · exact far_top h h1 (fun h2 => hj (Finset.mem_union.mpr (.inl h2)))
    exact far_top h h1 (fun h2 => hj (Finset.mem_union.mpr (.inr h2)))
  apply via_one L hr ha (R := R) (fun _ hi _ hj => cluster_near hi hj)
  intro i j hij hj
  by_cases hi : i ∈ A
  · exact far_top h hi hj
  exact (h i j).antisymm (le_of_not_gt fun h1 => he ⟨i,hi,j,hj,hij,h1⟩)

theorem small (hp : p ≠ 2) (L : Method p) (hr : Function.Injective r) (hR : 0 < R)
    (h : ∀ i j, ‖r i-r j‖ ≤ R) (hm : ∀ i, (cluster r Finset.univ R i).card ≤ 3) :
    Enough r := by
  by_cases he : ∃ i, (cluster r Finset.univ R i).card = 3
  · obtain ⟨a,ha⟩ := he
    exact via_three L hr ha (R := R) (fun _ hi _ hj => cluster_near hi hj)
      (fun _ hi _ hj => cluster_across hi hj (Finset.mem_univ _))
  have hn : ∀ i, (cluster r Finset.univ R i).card ≤ 2 := fun i =>
    Nat.le_of_lt_succ ((hm i).lt_of_ne (fun hi => he ⟨i,hi⟩))
  by_cases hh : ∀ i j, i ≠ j → ‖r i-r j‖ = R
  · intro d hd
    have hb : r 0-r 1 ≠ 0 := sub_ne_zero.mpr (hr.ne (by decide))
    exact (Residue.equal_depth hp hd hb (fun i j hij =>
      (hh i j hij).trans (hh 0 1 (by decide)).symm)).1.ge
  push Not at hh
  obtain ⟨a,b,hab,hh⟩ := hh
  exact pair_top L hr hR h hn ((hn a).antisymm
    (cluster_pair hR (Finset.mem_univ _) (Finset.mem_univ _) hab ((h a b).lt_of_ne hh)))

end TwistCompatibility.Genus2.MumfordV6.Tree
