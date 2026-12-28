import LabuteMildnessAndTameGaloisSystems.LmtTwinAction
import LabuteMildnessAndTameGaloisSystems.LmtGeneratorBound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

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

theorem twin_generates (p c m d : ℕ) :
    Subgroup.closure (Set.range (inertia p c m (d := d))) = ⊤ :=
  restricted_generates (letter p c m (d := d))

theorem twin_upper_rank (p c m d : ℕ) [Fact p.Prime] : Group.rank (twin p c m d) ≤ d+2 := by
  classical
  let s := Finset.univ.image (inertia p c m (d := d))
  have hs : Subgroup.closure (s : Set (twin p c m d)) = ⊤ := by
    simpa [s] using twin_generates p c m d
  exact (Group.rank_le hs).trans (Finset.card_image_le.trans_eq
    ((Finset.card_univ).trans (places_card d)))

end LabuteMildnessAndTameGaloisSystems

end
