import VizingCartesianDominationSystems.VcdAliabadi
import VizingCartesianDominationSystems.VcdReserve
import VizingCartesianDominationSystems.VcdEarnings

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  {D : Finset (V × W)}

theorem surplus_intermediate (hd : Dominates (G.boxProd H) D)
    (hdim : D.card ≤ gamma G * gamma H) :
    rho H * (3 * gamma G * price H) +
      price H * (gamma H * price G + rho H * gamma G) ≤
      rho H * (3 * D.card) + price H * (3 * D.card + rho H * price G) := by
  obtain ⟨P,hp,he⟩ := maximumPack H
  rw [← he]
  have h := reserve hd hdim P
  have hi := earnings hd hp
  have h1 := first_count hp hd
  have h2 := cross_price hd P
  have h3 := price_ge H
  have hu : income H D P + price H *
      (gamma H * price G + 2 * mass D (cloud H P) + mass D P) ≤
        price H * (3 * D.card + P.card * price G) := by
    linarith only [h, Nat.mul_le_mul_left (price H - gamma H) h2,
      congrArg (· * (gamma H * price G + (2 * mass D (cloud H P) + mass D P)))
        (Nat.sub_add_cancel h3),
      congrArg (· * (3 * D.card + P.card * price G)) (Nat.sub_add_cancel h3)]
  linarith only [hi,hu,Nat.mul_le_mul_left (price H) h1]

theorem weighted_surplus (hd : Dominates (G.boxProd H) D) :
    price H * (4 * gamma G * gamma H) + rho G * rho H * price H ≤
      price H * (6 * D.card) + rho G * rho H * gamma H := by
  by_cases hh : gamma H = 0
  · have := rho_le H
    simp [price, hh,show rho H = 0 by omega]
  by_cases hdim : D.card ≤ gamma G * gamma H
  · have hi := surplus_intermediate hd hdim
    have hc := ak_direct (transpose G H hd)
    rw [flip_card] at hc
    have hl : rho H ≤ price H := (rho_le H).trans (price_ge H)
    have ht := Nat.mul_le_mul_left (price H - rho H) hc
    have hu := Nat.sub_add_cancel hl
    linarith only [hi,ht,congrArg (· * (rho G * gamma H + gamma G * price H)) hu,
      congrArg (· * (3 * D.card)) hu,congrArg (· * (price H * gamma H)) (price_eq G),
      congrArg (· * (price H * gamma G)) (price_eq H),
      congrArg (· * (price H * rho H)) (price_eq G)]
  · have hi := Nat.mul_le_mul (rho_le G) (rho_le H)
    linarith only [Nat.mul_le_mul_left (price H) hi, Nat.mul_le_mul_left (price H) (Nat.le_of_not_ge hdim), Nat.zero_le (rho G * rho H * gamma H), Nat.zero_le (price H * gamma G * gamma H)]

end VizingCartesianDominationSystems
