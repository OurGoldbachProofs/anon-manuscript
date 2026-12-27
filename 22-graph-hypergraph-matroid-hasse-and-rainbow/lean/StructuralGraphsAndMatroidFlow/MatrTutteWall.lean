module

public import StructuralGraphsAndMatroidFlow.MatrTutteBerge

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

open Set SimpleGraph
namespace StructuralGraphsAndMatroidFlow
namespace TutteBerge
variable {V W : Type*} {G : SimpleGraph V} {d : ℕ}

lemma isolatedOdds (V : Type*) :
    (⊥ : SimpleGraph V).oddComponents.ncard = Nat.card V := by
  rw [← ncard_univ V]
  symm
  refine ncard_congr (fun v _ => (⊥ : SimpleGraph V).connectedComponentMk v) ?_ ?_ ?_
  · intro v _
    have heq : ((⊥ : SimpleGraph V).connectedComponentMk v).supp = {v} := by
      ext u
      rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, reachable_bot, mem_singleton_iff]
    change Odd ((⊥ : SimpleGraph V).connectedComponentMk v).supp.ncard
    rw [heq, ncard_singleton]
    exact odd_one
  · intro u v _ _ h
    exact reachable_bot.mp (ConnectedComponent.eq.mp h)
  · intro c
    exact c.ind (fun x _ => ⟨x, trivial, rfl⟩)

variable [Finite V]

theorem starDeletion (r : V) :
    oddAfter (starGraph r) {r} + 1 = Nat.card V := by
  have he : ((⊤ : (starGraph r).Subgraph).deleteVerts {r}).coe = ⊥ := by
    ext x y
    change ((x.val ∈ (Set.univ \ {r}) ∧ y.val ∈ (Set.univ \ {r}) ∧
      (starGraph r).Adj x.val y.val) ↔ False)
    rw [starGraph_adj]
    exact ⟨fun h => h.2.2.2.elim h.1.2 h.2.1.2, False.elim⟩
  rw [oddAfter, he, isolatedOdds, Nat.card_coe_set_eq, Subgraph.deleteVerts_verts,
    Subgraph.verts_top, ← compl_eq_univ_sdiff]
  simpa only [ncard_singleton] using ncard_compl_add_ncard ({r} : Set V)

theorem tutteBergeExtrema (G : SimpleGraph V) :
    ∃ ν : ℕ, IsGreatest {n | ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = n} ν ∧
      IsLeast (range fun S => Nat.card V + S.ncard - oddAfter G S) (2 * ν) := by
  obtain ⟨M, S, hm, hmax, he, hbound, _⟩ := tutteBerge G
  refine ⟨M.edgeSet.ncard, ⟨⟨M, hm, rfl⟩, ?_⟩, ⟨S, he.symm⟩, ?_⟩
  · rintro _ ⟨N, hn, rfl⟩
    exact hmax N hn
  rintro _ ⟨T, rfl⟩
  have := hbound T
  change 2 * M.edgeSet.ncard ≤ Nat.card V + T.ncard - oddAfter G T
  omega

theorem clawWall :
    oddAfter (starGraph (0 : Fin 4)) {0} = 3 ∧
    (starGraph (0 : Fin 4)).IsTutteViolator {0} ∧
    ¬ ∃ M : (starGraph (0 : Fin 4)).Subgraph, M.IsPerfectMatching := by
  have h := starDeletion (0 : Fin 4)
  rw [Nat.card_fin] at h
  have hv : (starGraph (0 : Fin 4)).IsTutteViolator {0} := by
    change ({0} : Set (Fin 4)).ncard < oddAfter (starGraph (0 : Fin 4)) {0}
    rw [ncard_singleton]
    omega
  exact ⟨by omega, hv, fun h' => tutte.mp h' {0} hv⟩

end TutteBerge
end StructuralGraphsAndMatroidFlow

