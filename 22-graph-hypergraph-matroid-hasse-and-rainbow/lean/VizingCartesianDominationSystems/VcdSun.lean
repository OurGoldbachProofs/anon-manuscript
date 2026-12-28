import VizingCartesianDominationSystems.VcdThirdColor
import VizingCartesianDominationSystems.VcdRanks

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  {D : Finset (V × W)}

theorem eligible_bound (hg : 3 ≤ gamma G) {p q c : V} (he : Eligible G p q c)
    (hd : Dominates (G.boxProd H) D) : 3 * gamma H ≤ D.card := by
  obtain ⟨M,z,R,hn,hz,hs,hi⟩ := reserve_one hd c
  have ht := eligible_swap G he
  have h : 2 * gamma H ≤ ∑ y, (R y).card := by
    apply color_pair H _ (Request G H M R p q) (Request G H M R q p)
    · exact fun _ ha => ⟨request_pos ha,requested_sees hg ht hs hn hz ha⟩
    · exact fun _ hb => ⟨request_pos hb,requested_sees hg he hs hn hz hb⟩
    · exact fun _ => request_cost he.1
    · exact fun _ hy => ⟨zero_sees hg he hs hn hz hy,zero_sees hg ht hs hn hz hy⟩
    · exact lonely hg hs
    · exact fun _ h => Or.inl h
  omega

theorem sun (hg : gamma G = 3) (H : SimpleGraph W) : Sharp G H := by
  obtain ⟨J,hle,hj,hm⟩ := maximal_graph G
  have hh := hj.trans hg
  obtain ⟨p,q,c,he⟩ := find_triple J hh hm
  apply spanning hle hj.ge
  obtain ⟨D,hd,hD⟩ := minimumSet (J.boxProd H)
  unfold Sharp
  rw [hh, ← hd]
  exact eligible_bound hh.ge he hD

theorem small (hg : gamma G ≤ 3) (H : SimpleGraph W) : Sharp G H := by
  rcases show gamma G = 0 ∨ gamma G = 1 ∨ gamma G = 2 ∨ gamma G = 3 by omega with h|h|h|h
  · exact rank_zero h H
  · exact rank_one h H
  · exact rank_two h H
  · exact sun h H

end VizingCartesianDominationSystems
