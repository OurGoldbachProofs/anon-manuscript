import VizingCartesianDominationSystems.VcdExtract
import VizingCartesianDominationSystems.VcdWeights

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V : Type*} (G : SimpleGraph V)

def Free (I : Finset V) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, Near G x y → x = y

theorem maximalFree (S : Finset V) : ∃ I ⊆ S, Free G I ∧ Covers G S I := by
  classical
  let F := select S.powerset (Free G)
  have he : (∅ : Finset V) ∈ F := selected.mpr ⟨Finset.mem_powerset.mpr
    (Finset.empty_subset _), by simp [Free]⟩
  obtain ⟨I,hi,hm⟩ := Finset.exists_max_image F Finset.card ⟨_,he⟩
  obtain ⟨hs,hf⟩ := selected.mp hi
  have sub := Finset.mem_powerset.mp hs
  refine ⟨I,sub,hf,fun x hx => ?_⟩
  by_contra hn
  have nx : x ∉ I := fun h => hn (hits_self G h)
  have hu : insert x I ∈ F := by
    refine selected.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hx sub), ?_⟩
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with hax|hai <;> rcases Finset.mem_insert.mp hb with hbx|hbi
    · exact hax.trans hbx.symm
    · exact (hn ⟨_,hbi,hax ▸ hab⟩).elim
    · exact (hn ⟨_,hai,turn G (hbx ▸ hab)⟩).elim
    · exact hf _ hai _ hbi hab
  have hh := hm _ hu
  rw [Finset.card_insert_of_notMem nx] at hh
  omega

theorem nonisolated (S : Finset V)
    (hn : ∀ x ∈ S, ∃ y ∈ S, x ≠ y ∧ Near G x y) : 2 * cost G S ≤ S.card := by
  classical
  obtain ⟨I,hi,hf,hc⟩ := maximalFree G S
  have hc' : Covers G S (S \ I) := by
    intro x hx
    by_cases h : x ∈ I
    · obtain ⟨y,hy,hne,he⟩ := hn x hx
      exact ⟨y, Finset.mem_sdiff.mpr ⟨hy,fun hyi => hne (hf _ h _ hyi he)⟩, he⟩
    · exact hits_self G (Finset.mem_sdiff.mpr ⟨hx,h⟩)
  have a := cost_le G hc
  have b := cost_le G hc'
  have c := Finset.card_sdiff_add_card_eq_card hi
  omega

theorem cost_join {S T U : Finset V} (h : ∀ x ∈ S, x ∈ T ∨ x ∈ U) :
    cost G S ≤ cost G T + cost G U := by
  obtain ⟨D,hd,hc⟩ := optimal G T
  rw [← hd]
  exact supplement G fun x hx => (h x hx).imp (hc x) id

end VizingCartesianDominationSystems
