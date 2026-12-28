import BostonMarkinMinimalRamificationLifting.BmrDiagonalMaps
import BostonMarkinMinimalRamificationLifting.BmrJetObstruction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

theorem model_not_kns (c m d : ℕ) : ¬ Semiabelian (model c m d) :=
  jet_nonsemi toJet (inertia c m none) (inertia c m (some none)) axes_basis

end BostonMarkinMinimalRamificationLifting

end
