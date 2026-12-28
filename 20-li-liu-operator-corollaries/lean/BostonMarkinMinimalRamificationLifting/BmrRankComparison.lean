import BostonMarkinMinimalRamificationLifting.BmrRankLower

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

variable {G I : Type} [Group G] [Finite G] [Fintype I] [DecidableEq I]

theorem test_rank_abelian (f : G →* Multiplicative (I → ZMod 4))
    (hf : ∀ i : I, ∃ g, (f g).toAdd = Pi.single i 1) :
    Fintype.card I ≤ Group.rank (Group.Abelianization G) := by
  apply test_rank (Group.Abelianization.lift f)
  intro i
  obtain ⟨g,hg⟩ := hf i
  exact ⟨Group.Abelianization.of g, by rw [Group.Abelianization.lift_apply_of, hg]⟩

theorem exact_rank (f : G →* Multiplicative (I → ZMod 4))
    (hf : ∀ i : I, ∃ g, (f g).toAdd = Pi.single i 1)
    (hu : Group.rank G ≤ Fintype.card I) :
    Group.rank G = Fintype.card I ∧ Group.rank (Group.Abelianization G) = Fintype.card I := by
  have hl := test_rank_abelian f hf
  have he := Group.rank_le_of_surjective _ (Group.Abelianization.surjective_of G)
  exact ⟨le_antisymm hu (hl.trans he), le_antisymm (he.trans hu) hl⟩

end BostonMarkinMinimalRamificationLifting

end
