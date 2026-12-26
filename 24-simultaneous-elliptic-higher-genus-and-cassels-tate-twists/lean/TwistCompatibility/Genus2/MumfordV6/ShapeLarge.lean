import TwistCompatibility.Genus2.MumfordV6.ShapeSmall

noncomputable section
namespace TwistCompatibility.Genus2.MumfordV6.Tree

open PadicGeneral PadicGeneral.Mumford Elliptic.Odd Module
local notation "I" => (Fin 5)
local notation "F" => ZMod 2

variable {p : ℕ} [Fact p.Prime] {r : Fin 5 → ℚ_[p]} {s t : Finset I}
variable {R S : ℝ} {i j a b : I}

/-- A sphere of three roots and two roots strictly inside it.
Every ball of strictly smaller radius stays on one side. -/
theorem sphere (hp : p ≠ 2) (L : Method p) (hr : Function.Injective r) (hR : 0 < R)
    (hs : s.card = 3) (ho : ∀ i ∈ s, ‖r i‖ = R) (hi : ∀ i ∉ s, ‖r i‖ < R) :
    Enough r := by
  have h (i : I) : ‖r i‖ ≤ R := by
    by_cases hj : i ∈ s
    · exact (ho i hj).le
    exact (hi i hj).le
  apply small hp L hr hR (fun i j => (Elliptic.Odd.norm_sub_le _ _).trans
    (max_le (h i) (h j)))
  intro a
  by_cases ha : a ∈ s
  · refine (Finset.card_le_card ?_).trans hs.le
    intro i h1
    by_contra hn
    have he := norm_dom ((hi i hn).trans_eq (ho a ha).symm)
    rw [norm_sub_rev,ho a ha] at he
    exact he.not_lt (cluster_bound h1)
  have hc : sᶜ.card ≤ 3 := by simp [Finset.card_compl,hs]
  refine (Finset.card_le_card ?_).trans hc
  intro i h1
  refine Finset.mem_compl.mpr (fun hn => ?_)
  have he := norm_dom ((hi a ha).trans_eq (ho i hn).symm)
  rw [ho i hn] at he
  exact he.not_lt (cluster_bound h1)

/-- A single point at the outermost level of a four-point subtree
can trade places with infinity. The three other points then sit on
one sphere, and both remaining points lie strictly inside. -/
theorem via_inversion (hp : p ≠ 2) (L : Method p) (hr : Function.Injective r)
    (hR : 0 < R) (hRS : R < S) (hs : s.card = 4) (ha : a ∈ s)
    (hf : ∀ i ∈ s, ∀ j ∉ s, ‖r i-r j‖ = S)
    (h : ∀ j ∈ s, j ≠ a → ‖r a-r j‖ = R) : Enough r := by
  have hc : (s.erase a).card = 3 := by rw [Finset.card_erase_of_mem ha,hs]
  have hn : Enough (invert r a) := by
    apply sphere hp L (invert_inj hr a) (inv_pos.mpr hR) hc
    · intro i hi
      obtain ⟨hi',hi''⟩ := Finset.mem_erase.mp hi
      rw [invert,norm_inv,norm_sub_rev,h i hi'' hi']
    intro i hi
    by_cases he : i = a
    · rw [he,invert_zero,norm_zero]
      exact inv_pos.mpr hR
    have hj : i ∉ s := fun hh => hi (Finset.mem_erase.mpr ⟨he,hh⟩)
    rw [invert,norm_inv,norm_sub_rev,hf a ha i hj]
    exact (inv_lt_inv₀ (hR.trans hRS) hR).mpr hRS
  intro d hd
  exact (hn _ (mul_ne_zero hd (gap_ne hr a))).trans (rank_invert hp hr hd a)

theorem large (hp : p ≠ 2) (L : Method p) (hr : Function.Injective r)
    (hs : s.card = 4) (hf : ∀ i ∈ s, ∀ j ∉ s, ‖r i-r j‖ = S)
    (hin : ∀ i ∈ s, ∀ j ∈ s, ‖r i-r j‖ < S) : Enough r := by
  obtain ⟨R,hR,hmax,a,ha,b,hb,hab⟩ := diameter hr (s := s) (by omega)
  have hRS := hab.symm.trans_lt (hin a ha b hb)
  by_cases he : ∃ x ∈ s, ∀ j ∈ s, j ≠ x → ‖r x-r j‖ = R
  · obtain ⟨x,hx,hh⟩ := he
    exact via_inversion hp L hr hR hRS hs hx hf hh
  push Not at he
  have hmin (i : I) (hi : i ∈ s) : 1 < (cluster r s R i).card := by
    obtain ⟨j,hj,hji,hij⟩ := he i hi
    exact cluster_pair hR hi hj hji.symm ((hmax _ hi _ hj).lt_of_ne hij)
  let A := cluster r s R a
  let B := cluster r s R b
  have hA : 1 < A.card := hmin a ha
  have hB : 1 < B.card := hmin b hb
  have hd : Disjoint A B := cluster_disjoint hab.ge
  have hsub : A ∪ B ⊆ s := Finset.union_subset (cluster_subset _ _ _ _) (cluster_subset _ _ _ _)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd] at hc
  have hu : A ∪ B = s := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_union_of_disjoint hd]; omega)
  apply via_two L hr (s := A) (t := B) (by omega) (by omega) hd hRS.le
    (fun _ hi _ hj => cluster_near hi hj) (fun _ hi _ hj => cluster_near hi hj)
  · intro i hi j hj
    have hi' := (Finset.mem_filter.mp hi).1
    have hj' := (Finset.mem_filter.mp hj).1
    exact (hmax _ hi' _ hj').antisymm
      (cluster_across hi (fun hh => Finset.disjoint_left.mp hd hh hj) hj')
  rw [hu]
  exact hf

theorem by_cases_tree (hp : p ≠ 2)
    (localProof : ∀ (s : Fin 5 → ℚ_[p]) (a : ℚ_[p]), Function.Injective s → a ≠ 0 →
      (One s ∨ Two s ∨ Three s) → 4 ≤ finrank (ZMod 2) (image s a))
    {r : Fin 5 → ℚ_[p]} {d : ℚ_[p]} (hr : Function.Injective r) (hd : d ≠ 0) :
    4 ≤ finrank (ZMod 2) (image r d) := by
  obtain ⟨R,hR,hmax,a,ha,b,hb,hab⟩ := diameter hr (s := Finset.univ) (by simp)
  have h (i j : I) := hmax i (Finset.mem_univ _) j (Finset.mem_univ _)
  by_cases he : ∃ i, (cluster r Finset.univ R i).card = 4
  · obtain ⟨i,hi⟩ := he
    exact large hp localProof hr hi (S := R) (fun _ hx _ hy => far_top h hx hy)
      (fun _ hx _ hy => cluster_near hx hy) d hd
  refine small hp localProof hr hR h ?_ d hd
  intro i
  have hlt := cluster_strict ha hb hab i
  have hne : (cluster r Finset.univ R i).card ≠ 4 := fun hh => he ⟨i,hh⟩
  simp only [Finset.card_univ,Fintype.card_fin] at hlt
  omega

end TwistCompatibility.Genus2.MumfordV6.Tree
