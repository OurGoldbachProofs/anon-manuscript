import VizingCartesianDominationSystems.VcdComponents

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  {S : Finset V}

noncomputable def rest (S : Finset V) := select Finset.univ (· ∉ S)

theorem in_rest {x : V} : x ∈ rest S ↔ x ∉ S := by simp [rest,selected]

theorem rest_sealed (hs : Sealed G S) : Sealed G (rest S) := by
  intro x hx y hy
  exact in_rest.mpr fun h => in_rest.mp hx (hs _ h _ (turn _ hy))

theorem partition_count {U : Type*} (D : Finset U) (f : U → V) (S : Finset V) :
    (select D (fun z => f z ∈ S)).card + (select D (fun z => f z ∈ rest S)).card =
      D.card := by
  simp_rw [in_rest]
  exact split_card _ _

theorem split_gamma (hs : Sealed G S) :
    gamma G = gamma (piece G S) + gamma (piece G (rest S)) := by
  apply le_antisymm
  · rw [piece_cost hs,piece_cost (rest_sealed hs)]
    exact cost_join G fun x _ => (Classical.em (x ∈ S)).imp_right in_rest.mpr
  obtain ⟨D,he,hd⟩ := minimumSet G
  rw [← he]
  exact (Nat.add_le_add (piece_lower hs D fun x _ => hd x)
    (piece_lower (rest_sealed hs) D fun x _ => hd x)).trans (partition_count D id S).le

theorem split_sharp (hs : Sealed G S) (ha : Sharp (piece G S) H)
    (hb : Sharp (piece G (rest S)) H) : Sharp G H := by
  obtain ⟨D,he,hd⟩ := minimumSet (G.boxProd H)
  unfold Sharp at *
  rw [split_gamma hs,Nat.add_mul,← he]
  exact (Nat.add_le_add (ha.trans (piece_box hd hs))
    (hb.trans (piece_box hd (rest_sealed hs)))).trans (partition_count D Prod.fst S).le

theorem four_split (hg : gamma G = 4) (hs : Sealed G S) (h1 : S.Nonempty)
    (h2 : (rest S).Nonempty) (H : SimpleGraph W) : Sharp G H := by
  have hp : Nonempty S := h1.to_subtype
  have hq : Nonempty (rest S) := h2.to_subtype
  have i := gamma_pos (piece G S)
  have j := gamma_pos (piece G (rest S))
  have k := split_gamma hs
  exact split_sharp hs (small (by omega) H) (small (by omega) H)

end VizingCartesianDominationSystems
