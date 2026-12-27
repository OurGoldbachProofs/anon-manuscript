module

public import StructuralGraphsAndMatroidFlow.SpecFriendship

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

open Matrix SimpleGraph
namespace StructuralGraphsAndMatroidFlow
namespace Spectral

variable {V : Type*} {G : SimpleGraph V}

lemma spokePair {x y : V} (h : G.IsUniversal x)
    (hp : (⊤ : (G.induce ({x}ᶜ : Set V)).Subgraph).IsPerfectMatching) (hy : y ≠ x) :
    ∃! z, G.Adj x z ∧ G.Adj y z := by
  let v : ({x}ᶜ : Set V) := ⟨y, hy⟩
  obtain ⟨w, hw, hu⟩ := hp.1 (hp.2 v)
  refine ⟨w, ⟨h (Ne.symm w.property), hw⟩, ?_⟩
  rintro z ⟨hz, h'⟩
  exact congrArg Subtype.val (hu ⟨z, hz.ne'⟩ h')

lemma windmillFriendship {x : V} (h : G.IsUniversal x)
    (hp : (⊤ : (G.induce ({x}ᶜ : Set V)).Subgraph).IsPerfectMatching) :
    Friendship G := by
  intro y z hyz
  by_cases hy : y = x
  · subst y
    exact spokePair h hp hyz.symm
  by_cases hz : z = x
  · subst z
    simpa only [and_comm] using spokePair h hp hyz
  refine ⟨x, ⟨(h (Ne.symm hy)).symm, (h (Ne.symm hz)).symm⟩, ?_⟩
  rintro u ⟨hu, hu'⟩
  by_contra he
  let w : ({x}ᶜ : Set V) := ⟨u, he⟩
  have e : (⟨y, hy⟩ : ({x}ᶜ : Set V)) = ⟨z, hz⟩ :=
    (hp.1 (hp.2 w)).unique hu.symm hu'.symm
  exact hyz (congrArg Subtype.val e)

theorem friendshipIff [Fintype V] [Nonempty V] [DecidableRel G.Adj] :
    Friendship G ↔ ∃ x, G.IsUniversal x ∧
      (⊤ : (G.induce ({x}ᶜ : Set V)).Subgraph).IsPerfectMatching :=
  ⟨friendship, fun ⟨_, h, hp⟩ => windmillFriendship h hp⟩

theorem zeroBlades : Friendship (⊤ : SimpleGraph (Fin 1)) :=
  fun _ _ h => (h (Subsingleton.elim _ _)).elim

theorem oneBlade : Friendship (⊤ : SimpleGraph (Fin 3)) := by
  intro x y h
  obtain ⟨z, hz⟩ := Fintype.card_eq_one_iff.mp
    (show Fintype.card ((⊤ : SimpleGraph (Fin 3)).commonNeighbors x y) = 1 by
      rw [card_commonNeighbors_top h]; decide)
  exact ⟨z, z.property, fun w hw => congrArg Subtype.val (hz ⟨w, hw⟩)⟩

end Spectral
end StructuralGraphsAndMatroidFlow
