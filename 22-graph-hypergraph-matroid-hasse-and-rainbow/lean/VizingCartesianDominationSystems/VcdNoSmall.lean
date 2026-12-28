import VizingCartesianDominationSystems.VcdFilters
import VizingCartesianDominationSystems.VcdSamplePrice

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  {D : Finset (V × W)}

theorem thin_inequality (hd : Dominates (G.boxProd H) D) :
    42 * gamma G * gamma H ≤
      60 * D.card + 12 * (gamma G * rho H) + 9 * (gamma H * rho G) := by
  have h := global_count (triple_tariff G) hd
  have j := Nat.mul_le_mul_left (gamma H)
    (Nat.div_mul_le_self (capacity G 2 + 3 * rho G) 2)
  have k := sample_cap hd
  linarith only [h,j,k,congrArg (gamma G * ·) (price_eq H)]

end VizingCartesianDominationSystems
