import VizingCartesianDominationSystems.VcdTariffCost
import VizingCartesianDominationSystems.VcdSplitMass

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  {D : Finset (V × W)}

theorem capped_price (hd : Dominates (G.boxProd H) D) {P : Finset W} (hp : Pack H P) :
    P.card * price G ≤
      (∑ y ∈ P, min (loadAt (flipSet D) y) (gamma G)) + mass D (cloud H P) := by
  have h := capped_sum hd hp
  rw [← price_eq, Nat.mul_add] at h
  omega

theorem cost_cap (hd : Dominates (G.boxProd H) D) {P : Finset V} (hp : Pack G P) :
    (gamma G + P.card) * price H ≤
      3 * D.card + ∑ x ∈ P, min (loadAt D x) (gamma H) := by
  have ha := transpose G H hd
  have hi := capped_price ha hp
  rw [flip_flip] at hi
  have hj := cross_price ha P
  rw [flip_card] at hj
  have hk := orderPrice ha hp
  rw [Nat.add_mul]
  omega

end VizingCartesianDominationSystems
