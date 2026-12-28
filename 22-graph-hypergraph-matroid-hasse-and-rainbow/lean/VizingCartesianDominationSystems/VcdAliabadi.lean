import VizingCartesianDominationSystems.VcdTariffCost

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  {D : Finset (V × W)}

theorem ak_partition (hd : Dominates (G.boxProd H) D) {P : Finset W} (hp : Pack H P) :
    P.card * gamma G + (P.card + cost H (missed H P)) * price G ≤ 3 * D.card := by
  rw [Nat.add_mul]
  have h := first_count hp hd
  have i := orderPrice hd hp
  have j := left_price hd P
  omega

theorem ak_direct (hd : Dominates (G.boxProd H) D) :
    rho H * gamma G + gamma H * price G ≤ 3 * D.card := by
  obtain ⟨P,hp,he⟩ := maximumPack H
  rw [← he]
  exact (Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ (extend_cost H P))).trans
    (ak_partition hd hp)

theorem ak_asymmetric (hd : Dominates (G.boxProd H) D) :
    2 * gamma G * gamma H + gamma G * rho H ≤ 3 * D.card + rho G * gamma H := by
  have h := ak_direct hd
  have e := congrArg (gamma H * ·) (price_eq G)
  linarith only [h,e]

theorem two_thirds_placement (hd : Dominates (G.boxProd H) D) :
    2 * gamma G * gamma H ≤ 3 * D.card := by
  have h := ak_asymmetric hd
  have i := ak_asymmetric (transpose G H hd)
  rw [flip_card] at i
  linarith only [h,i]

theorem aliabadi_krop (G : SimpleGraph V) (H : SimpleGraph W) :
    2 * gamma G * gamma H ≤ 3 * gamma (G.boxProd H) := by
  obtain ⟨D,he,hd⟩ := minimumSet (G.boxProd H)
  rw [← he]
  exact two_thirds_placement hd

theorem ak_correction (G : SimpleGraph V) (H : SimpleGraph W) :
    2 * gamma G * gamma H + ((gamma G * rho H - rho G * gamma H) + (rho G * gamma H - gamma G * rho H)) ≤
      3 * gamma (G.boxProd H) := by
  obtain ⟨D,he,hd⟩ := minimumSet (G.boxProd H)
  have h := ak_asymmetric hd
  have i := ak_asymmetric (transpose G H hd)
  rw [flip_card, mul_comm (gamma H) (rho G), mul_comm (rho H) (gamma G),
    mul_assoc 2, mul_comm (gamma H) (gamma G), ← mul_assoc] at i
  rw [← he]
  omega

end VizingCartesianDominationSystems
