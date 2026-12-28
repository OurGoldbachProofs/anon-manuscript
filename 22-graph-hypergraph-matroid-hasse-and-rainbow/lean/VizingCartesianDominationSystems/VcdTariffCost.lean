import VizingCartesianDominationSystems.VcdBilling
import VizingCartesianDominationSystems.VcdPackBound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  {D : Finset (V × W)}

noncomputable def price (G : SimpleGraph V) := 2 * gamma G - rho G

theorem price_eq (G : SimpleGraph V) : price G + rho G = 2 * gamma G :=
  Nat.sub_add_cancel (by have := rho_le G; omega)

theorem price_ge (G : SimpleGraph V) : gamma G ≤ price G := by
  have := price_eq G
  have := rho_le G
  omega

theorem left_price (hd : Dominates (G.boxProd H) D) (P : Finset W) :
    cost H (missed H P) * price G + mass D P + 2 * mass D (cloud H P) ≤ 3 * D.card := by
  have h := left_count (pair_tariff G) hd P
  rw [← price_eq, Nat.mul_add] at h
  have := mass_split D H P
  omega

theorem orderPrice (hd : Dominates (G.boxProd H) D) {P : Finset W} (hp : Pack H P) :
    P.card * price G ≤ mass D P + mass D (cloud H P) := by
  have h := second_count hp hd
  rw [← price_eq, Nat.mul_add] at h
  omega

theorem cross_price (hd : Dominates (G.boxProd H) D) (P : Finset W) :
    gamma H * price G + (2 * mass D (cloud H P) + mass D P) ≤
      3 * D.card + P.card * price G := by
  have h := left_price hd P
  have hh := Nat.mul_le_mul_right (price G) (extend_cost H P)
  rw [Nat.add_mul] at hh
  omega

end VizingCartesianDominationSystems
