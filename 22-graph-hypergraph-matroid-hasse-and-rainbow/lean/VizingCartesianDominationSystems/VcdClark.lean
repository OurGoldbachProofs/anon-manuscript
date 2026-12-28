import VizingCartesianDominationSystems.VcdBilling

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  {D : Finset (V × W)}

theorem clark_suen (G : SimpleGraph V) (H : SimpleGraph W) :
    gamma G * gamma H ≤ 2 * gamma (G.boxProd H) := by
  obtain ⟨D,he,hd⟩ := minimumSet (G.boxProd H)
  have hh := global_count (single_tariff G) hd
  rw [one_mul, mul_zero, add_zero, he, mul_comm (gamma H)] at hh
  exact hh

theorem bresar (G : SimpleGraph V) (H : SimpleGraph W) :
    2 * gamma G * gamma H ≤ 3 * gamma (G.boxProd H) + rho G * gamma H := by
  obtain ⟨D,he,hd⟩ := minimumSet (G.boxProd H)
  have hh := global_count (pair_tariff G) hd
  rw [he] at hh
  linarith only [hh]

end VizingCartesianDominationSystems
