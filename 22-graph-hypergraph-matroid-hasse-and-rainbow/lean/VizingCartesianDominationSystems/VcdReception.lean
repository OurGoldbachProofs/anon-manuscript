import VizingCartesianDominationSystems.VcdGapOne
import VizingCartesianDominationSystems.VcdBilling

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V W : Type*} (G : SimpleGraph V) (S Q : Finset V) (f : V → V)

def Satisfied (D : Finset V) (z : V) : Prop :=
  (∃ x ∈ D, x ∈ cell S f z) ∨ Covers G (cell S f z) D

def Fair (G : SimpleGraph V) (S Q : Finset V) (f : V → V) : Prop := ∀ D, (select Q (Satisfied G S f D)).card ≤ D.card

variable [Fintype V] [Fintype W] {H : SimpleGraph W} {D : Finset (V × W)}

theorem receive (hd : Dominates (G.boxProd H) D) (z : V) :
    Dominates H (select Finset.univ fun y => Satisfied G S f (row (flipSet D) y) z) := by
  intro y
  by_cases h : Covers G (cell S f z) (row (flipSet D) y)
  · exact hits_self H (selected.mpr ⟨Finset.mem_univ _,Or.inr h⟩)
  unfold Covers at h
  push Not at h
  obtain ⟨x,hx,h0⟩ := h
  obtain ⟨⟨u,v⟩,hu,he⟩ := hd (x,y)
  rcases (product_near G H).mp he with ⟨e,rfl⟩|⟨e,rfl⟩
  · exact (h0 ⟨u,in_row.mpr (flip_mem.mpr hu),e⟩).elim
  · exact ⟨v,selected.mpr ⟨Finset.mem_univ _,
      Or.inl ⟨_,in_row.mpr (flip_mem.mpr hu),hx⟩⟩,e⟩

theorem reception (h : Fair G S Q f) (H : SimpleGraph W) :
    Q.card * gamma H ≤ gamma (G.boxProd H) := by
  obtain ⟨E,he,hd⟩ := minimumSet (G.boxProd H)
  have hi := Finset.sum_le_sum (s := Q) fun z _ => gamma_le H (receive G S f hd z)
  rw [const_sum, count_swap] at hi
  have ht := Finset.sum_le_sum (s := Finset.univ) fun y _ => h (row (flipSet E) y)
  change _ ≤ ∑ y, loadAt (flipSet E) y at ht
  rw [total_load,flip_card,he] at ht
  exact hi.trans ht

end VizingCartesianDominationSystems
