import VizingCartesianDominationSystems.VcdAnchors
import VizingCartesianDominationSystems.VcdSignals

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  {D : Finset (V × W)}

theorem reserve_one (hd : Dominates (G.boxProd H) D) (c : V) :
    ∃ (M : Finset W) (z : W → V) (R : W → Finset V),
      (∀ y, Near G c (z y)) ∧ (∀ y, y ∉ M → z y = c) ∧ Supplies G H R z M ∧
      gamma H + (∑ y, (R y).card) ≤ D.card := by
  classical
  obtain ⟨M,z,hf,hs,hc,hn,hz,hz'⟩ := anchor_points hd c
  refine ⟨M,z,residual D z,hn,hz,survives hd hf hs hn hz,?_⟩
  let p := fun y => (z y,y) ∈ D
  have he : ∀ y, Sees H p y := by
    intro y
    by_cases hy : Hits H (row D c) y
    · obtain ⟨v,hv,hvy⟩ := hy
      have nv : v ∉ M := fun h => (in_missed H).mp (hs h) (hits_self H hv)
      exact ⟨v,hvy,by unfold p; rw [hz v nv]; exact in_row.mp hv⟩
    · obtain ⟨v,hv,hvy⟩ := hc y ((in_missed H).mpr hy)
      exact ⟨v,hvy,hz' v hv⟩
  have hi (y : W) : bit (p y) + (residual D z y).card ≤ loadAt (flipSet D) y := by
    by_cases h : p y
    · rw [bit_yes h]
      have hsub : insert (z y) (residual D z y) ⊆ row (flipSet D) y := by
        exact Finset.insert_subset (in_row.mpr (flip_mem.mpr h)) (sub_select _ _)
      have h' := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [survivor])] at h'
      unfold loadAt
      omega
    · rw [bit_no h,zero_add]
      exact Finset.card_le_card (sub_select _ _)
  have ht := Finset.sum_le_sum (s := Finset.univ) fun y _ => hi y
  rw [Finset.sum_add_distrib,total_load,flip_card] at ht
  exact (Nat.add_le_add (signal_cost H he) le_rfl).trans ht

end VizingCartesianDominationSystems
