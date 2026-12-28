import VizingCartesianDominationSystems.VcdAnchors
import VizingCartesianDominationSystems.VcdPackBound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  {D : Finset (V × W)}

def Saved (G : SimpleGraph V) (H : SimpleGraph W) (D : Finset (V × W)) (c : V)
    (S : Finset (V × W)) : Prop := S ⊆ D ∧ gamma H ≤ S.card ∧
    (∀ a b, (a,b) ∈ S → Near G c a) ∧
    ∀ y, ∃ t, ∀ x a b, (a,b) ∈ S → Near (G.boxProd H) (x,y) (a,b) → Near G x t

theorem save_block (hd : Dominates (G.boxProd H) D) (c : V) : ∃ S, Saved G H D c S := by
  classical
  obtain ⟨M,z,hf,hs,hc,hn,hz,hw⟩ := anchor_points hd c
  let T := row D c ∪ M
  let e : W ↪ V × W := ⟨fun y => (z y,y),fun a b h => congrArg Prod.snd h⟩
  have eq {a : V} {b : W} (h : (a,b) ∈ T.map e) : b ∈ T ∧ a = z b := by
    obtain ⟨v,hv,he⟩ := Finset.mem_map.mp h
    change (z v,v) = (a,b) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨hv,rfl⟩
  have nc {v : W} (hv : v ∈ row D c) : v ∉ M :=
    fun h => (in_missed H).mp (hs h) (hits_self H hv)
  refine ⟨T.map e,?_,?_,?_,?_⟩
  · rintro ⟨a,b⟩ h
    obtain ⟨hb,rfl⟩ := eq h
    rcases Finset.mem_union.mp hb with hm|hm
    · rw [hz b (nc hm)]
      exact in_row.mp hm
    · exact hw b hm
  · rw [Finset.card_map]
    apply gamma_le
    intro y
    by_cases h : Hits H (row D c) y
    · exact enlarge H Finset.subset_union_left h
    · exact enlarge H Finset.subset_union_right (hc y ((in_missed H).mpr h))
  · intro a b h
    rw [(eq h).2]
    exact hn b
  · intro y
    refine ⟨z y,fun x a b h ne => ?_⟩
    obtain ⟨hb,rfl⟩ := eq h
    rcases (product_near G H).mp ne with ⟨he,rfl⟩|⟨he,rfl⟩
    · exact he
    · by_cases hy : y ∈ M
      · rcases Finset.mem_union.mp hb with hu|hu
        · exact ((in_missed H).mp (hs hy) ⟨_,hu,he⟩).elim
        · rw [hf _ hy _ hu he]; exact near_self G _
      · rw [hz y hy]; exact turn G (hn b)

end VizingCartesianDominationSystems
