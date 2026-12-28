import VizingCartesianDominationSystems.VcdRatioBand
import VizingCartesianDominationSystems.VcdPackSurplus

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  {D : Finset (V × W)}

theorem packing_gain (hd : Dominates (G.boxProd H) D)
    (h : 178875000 * D.card < 119370083 * gamma G * gamma H) :
    120083 * gamma G * gamma H * price H + 29812500 * rho G * rho H * gamma H ≤
      29812500 * rho G * rho H * price H := by
  have hp := lower_band hd h
  have hq := lower_band (transpose G H hd) (by rw [flip_card]; linarith only [h])
  have hr := chord_bound hq (upper_band hd h)
  linarith only [Nat.mul_le_mul_left (250 * rho G) hr,
    Nat.mul_le_mul_right (gamma H * price H) hp,
    congrArg (· * (rho G * gamma H)) (price_eq H),
    congrArg (· * (rho G * rho H)) (price_eq H)]

theorem improved_placement (hd : Dominates (G.boxProd H) D) :
    119370083 * gamma G * gamma H ≤ 178875000 * D.card := by
  by_contra! h
  have hp : 0 < price H := by
    have hh : gamma H ≠ 0 := fun he => by rw [he, mul_zero] at h; omega
    have := price_ge H
    omega
  have he := Nat.mul_lt_mul_of_pos_left h hp
  linarith only [packing_gain hd h, weighted_surplus hd, he]

theorem improved (G : SimpleGraph V) (H : SimpleGraph W) :
    119370083 * gamma G * gamma H ≤ 178875000 * gamma (G.boxProd H) := by
  obtain ⟨D,he,hd⟩ := minimumSet (G.boxProd H)
  rw [← he]
  exact improved_placement hd

theorem thousand_one (G : SimpleGraph V) (H : SimpleGraph W) :
    1001 * gamma G * gamma H ≤ 1500 * gamma (G.boxProd H) := by
  linarith only [improved G H,Nat.zero_le (gamma G * gamma H)]

end VizingCartesianDominationSystems
