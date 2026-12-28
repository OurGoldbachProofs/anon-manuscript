import VizingCartesianDominationSystems.VcdResidual
import VizingCartesianDominationSystems.VcdExtensions

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  {D : Finset (V × W)}

theorem rank_zero (h : gamma G = 0) (H : SimpleGraph W) : Sharp G H := by
  simp [Sharp,h]

theorem rank_one (h : gamma G = 1) (H : SimpleGraph W) : Sharp G H := by
  have hg : rho G = gamma G := by
    obtain ⟨P,hp,_⟩ := minimumSet G
    obtain ⟨x,_⟩ := Finset.card_pos.mp (show 0 < P.card by omega)
    have hx : Pack G {x} := by
      intro z
      exact (Finset.card_le_card (sub_select {x} (Near G z))).trans (by simp)
    have hi := pack_le G hx
    rw [Finset.card_singleton] at hi
    have := rho_le G
    omega
  exact sharp_pack hg H

theorem rank_two (h : gamma G = 2) (H : SimpleGraph W) : Sharp G H := by
  obtain ⟨P,hp,_⟩ := minimumSet G
  obtain ⟨c,_⟩ := Finset.card_pos.mp (show 0 < P.card by omega)
  obtain ⟨D,he,hd⟩ := minimumSet (G.boxProd H)
  obtain ⟨M,z,R,_,_,hs,hi⟩ := reserve_one hd c
  have ha : gamma H ≤ ∑ y, bit (0 < (R y).card) := by
    apply signal_cost
    intro y
    by_cases hh : 0 < (R y).card
    · exact signal_self H hh
    obtain ⟨w,hw⟩ := no_single (G := G) (by omega) (z y)
    obtain ⟨t,ht,_,hm,_⟩ := hs y w hw (fun ⟨_,ha,_⟩ => hh (Finset.card_pos.mpr ⟨_,ha⟩))
    exact ⟨t,ht,Finset.card_pos.mpr ⟨w,hm⟩⟩
  have ht : gamma H ≤ ∑ y, (R y).card := by
    refine ha.trans (Finset.sum_le_sum fun y _ => ?_)
    by_cases hh : 0 < (R y).card
    · rw [bit_yes hh]; exact hh
    · rw [bit_no hh]; omega
  unfold Sharp
  rw [h]
  omega

end VizingCartesianDominationSystems
