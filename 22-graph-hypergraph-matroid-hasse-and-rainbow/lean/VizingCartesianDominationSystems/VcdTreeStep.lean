import VizingCartesianDominationSystems.VcdIndependent
import Mathlib.Combinatorics.SimpleGraph.Acyclic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V : Type*} {G : SimpleGraph V}

theorem toward_root (h : G.IsTree) (u v : V) :
    ∃ a, Near G v a ∧ ∀ x, Near G v x → G.dist u x ≤ G.dist u v → (x = v ∨ x = a) := by
  obtain ⟨p,hp,he⟩ := (h.connected u v).exists_path_of_dist
  by_cases hx : ∃ x, G.Adj v x ∧ G.dist u x ≤ G.dist u v
  · have hs (x : V) (ha : G.Adj v x) (hl : G.dist u x ≤ G.dist u v) : x = p.penultimate := by
      apply h.isAcyclic.eq_penultimate_of_adj_end hp ha
      by_contra hn
      obtain ⟨q,hq,hd⟩ := (h.connected u x).exists_path_of_dist
      have hv := h.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hq hp ha.symm hn
      have hl' := h.isAcyclic.path_concat hp hq ha hv
      rw [hl',SimpleGraph.Walk.length_concat] at hd
      omega
    obtain ⟨a,ha,hl⟩ := hx
    refine ⟨a,Or.inr ha,fun x he' hle => ?_⟩
    exact he'.imp Eq.symm fun hax => (hs _ hax hle).trans (hs _ ha hl).symm
  · exact ⟨v,near_self G v,fun x he' hl => Or.inl
      (he'.resolve_right (fun ha => hx ⟨x,ha,hl⟩)).symm⟩

def Peelable (G : SimpleGraph V) := ∀ S : Finset V, S.Nonempty →
  ∃ v ∈ S, ∃ a, Near G v a ∧ ∀ x ∈ S, ∀ y, Near G v y → Near G x y → Near G x a

theorem tree_peel (h : G.IsTree) : Peelable G := by
  intro S hn
  let u := h.connected.nonempty.some
  obtain ⟨v,hv,hm⟩ := Finset.exists_max_image S (G.dist u) hn
  obtain ⟨a,ha,ht⟩ := toward_root h u v
  refine ⟨v,hv,a,ha,fun x hx y hy he => ?_⟩
  have hl := hm _ hx
  by_cases hi : G.dist u y ≤ G.dist u v
  · rcases ht _ hy hi with rfl|rfl
    · rcases ht x (turn G he) hl with rfl|rfl
      · exact ha
      · exact near_self G _
    · exact he
  · obtain ⟨b,_,hu⟩ := toward_root h u y
    have he1 := hu _ (turn G hy) (by omega)
    have he2 := hu _ (turn G he) (by omega)
    have hvy : v ≠ y := by rintro rfl; omega
    have hxy : x ≠ y := by rintro rfl; omega
    rw [(he2.resolve_left hxy).trans (he1.resolve_left hvy).symm]
    exact ha

end VizingCartesianDominationSystems
