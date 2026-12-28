import BostonMarkinMinimalRamificationLifting.BmrDiagonal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

variable {G I : Type} [Group G]

theorem restricted_generates (g : I → G) :
    Subgroup.closure (Set.range (fun i =>
      (⟨g i, Subgroup.subset_closure (Set.mem_range_self i)⟩ :
        Subgroup.closure (Set.range g)))) = ⊤ := by
  apply top_unique
  rw [← Subgroup.closure_preimage_eq_top (Set.range g)] 
  apply Subgroup.closure_mono
  intro a ha
  obtain ⟨i,hi⟩ := ha
  exact ⟨i,Subtype.ext hi⟩

theorem model_generates (c m d : ℕ) :
    Subgroup.closure (Set.range (inertia c m (d := d))) = ⊤ :=
  restricted_generates (letter c m (d := d))

theorem model_upper_rank (c m d : ℕ) : Group.rank (model c m d) ≤ d+2 := by
  classical
  let s := Finset.univ.image (inertia c m (d := d))
  have hs : Subgroup.closure (s : Set (model c m d)) = ⊤ := by
    simpa [s] using model_generates c m d
  exact (Group.rank_le hs).trans (Finset.card_image_le.trans_eq
    ((Finset.card_univ).trans (places_card d)))

end BostonMarkinMinimalRamificationLifting

end
