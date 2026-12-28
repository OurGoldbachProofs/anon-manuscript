import VizingCartesianDominationSystems.VcdPairBudget
import VizingCartesianDominationSystems.VcdExtract

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

theorem triple_tariff : Tariff G 3 ((capacity G 2 + 3 * rho G) / 2) := by
  intro S
  have h := tripleEstimate G S
  omega

theorem sparse_tariff : Tariff G 3 (2 * capacity G 2) := by
  intro S
  obtain ⟨T,_,ht,h⟩ := trim G S
  have he : T.card ≤ capacity G 2 := (bestLimited G 2).choose_spec.2 T ht
  have := cost_card G T
  omega

end VizingCartesianDominationSystems
