import VizingCartesianDominationSystems.VcdPacking

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)

theorem product_near {x u : V} {y v : W} :
    Near (G.boxProd H) (x,y) (u,v) ↔ (Near G x u ∧ y = v) ∨ (Near H y v ∧ x = u) := by
  simp only [Near, SimpleGraph.boxProd_adj, Prod.mk.injEq]
  tauto

def flipSet (D : Finset (V × W)) : Finset (W × V) := D.map (Equiv.prodComm V W).toEmbedding

theorem flip_mem {D : Finset (V × W)} {x : V} {y : W} :
    (y,x) ∈ flipSet D ↔ (x,y) ∈ D := by
  simp [flipSet]

theorem flip_card (D : Finset (V × W)) : (flipSet D).card = D.card := Finset.card_map _

theorem flip_flip (D : Finset (V × W)) : flipSet (flipSet D) = D := by
  ext ⟨x,y⟩
  rw [flip_mem, flip_mem]

theorem transpose {D : Finset (V × W)} (h : Dominates (G.boxProd H) D) :
    Dominates (H.boxProd G) (flipSet D) := by
  rintro ⟨y,x⟩
  obtain ⟨⟨u,v⟩, hm, hn⟩ := h (x,y)
  exact ⟨(v,u), flip_mem.mpr hm, (product_near H G).mpr ((product_near G H).mp hn).symm⟩

variable [Fintype V] [Fintype W]

theorem comm_le : gamma (H.boxProd G) ≤ gamma (G.boxProd H) := by
  obtain ⟨D, he, hd⟩ := minimumSet (G.boxProd H)
  exact (gamma_le _ (transpose G H hd)).trans (flip_card D ▸ he.le : (flipSet D).card ≤ _)

theorem gamma_comm : gamma (G.boxProd H) = gamma (H.boxProd G) :=
  Nat.le_antisymm (comm_le H G) (comm_le G H)

end VizingCartesianDominationSystems
