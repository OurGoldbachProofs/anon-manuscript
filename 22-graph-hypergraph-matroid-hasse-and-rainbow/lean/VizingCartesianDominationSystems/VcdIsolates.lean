import VizingCartesianDominationSystems.VcdSparse
import VizingCartesianDominationSystems.VcdLayers

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V : Type*} (G : SimpleGraph V)

def Alone (S : Finset V) (x : V) := ∀ y ∈ S, Near G x y → x = y

theorem strip (S : Finset V) :
    2 * cost G (select S fun x => ¬ Alone G S x) ≤ (select S fun x => ¬ Alone G S x).card := by
  refine nonisolated G _ fun x hx => ?_
  obtain ⟨hx,hn⟩ := selected.mp hx
  unfold Alone at hn
  push Not at hn
  obtain ⟨y,hy,he,hne⟩ := hn
  exact ⟨y,selected.mpr ⟨hy,fun h => hne (h _ hx (turn G he)).symm⟩,hne,he⟩

theorem clean_extract (U B : Finset V) (hs : U ⊆ B) :
    ∃ P ⊆ U, Pack G P ∧ (∀ x ∈ P, Alone G B x) ∧ 2 * cost G U ≤ B.card + P.card := by
  let A := select B (Alone G B)
  let I := select U (Alone G B)
  let N := select B (fun x => ¬ Alone G B x)
  obtain ⟨P,hp,hk,he⟩ := extractPack G I
  have hi : I ⊆ A := fun _ hx => selected.mpr ⟨hs (selected.mp hx).1,(selected.mp hx).2⟩
  refine ⟨P,Finset.Subset.trans hp (sub_select _ _),hk,fun _ hx => (selected.mp (hp hx)).2,?_⟩
  have h : cost G U ≤ cost G I + cost G N := by
    refine cost_join G fun x hx => ?_
    by_cases ha : Alone G B x
    · exact Or.inl (selected.mpr ⟨hx,ha⟩)
    · exact Or.inr (selected.mpr ⟨hs hx,ha⟩)
  have hh : 2 * cost G N ≤ N.card := strip G B
  have hn : A.card + N.card = B.card := split_card _ _
  have := Finset.card_le_card hi
  omega

end VizingCartesianDominationSystems
