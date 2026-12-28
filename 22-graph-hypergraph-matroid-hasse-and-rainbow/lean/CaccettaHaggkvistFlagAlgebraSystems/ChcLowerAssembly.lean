import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerRoot000
import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerRoot001
import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerRoot002
import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerRoot010
import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerRoot011
import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerRoot012
import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerRoot020
import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerRoot021
import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerRoot022
import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerRoot100
import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerRoot101
import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerRoot102
import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerRoot110
import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerRoot111
import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerRoot112
import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerRoot120
import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerRoot121
import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerRoot122
import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerRoot200
import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerRoot201
import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerRoot202
import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerRoot210
import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerRoot211
import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerRoot212
import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerRoot220
import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerRoot221
import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerRoot222
import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerFactor0
import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerFactor1
import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerFactor4
import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerFactor5
import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerFactor8
import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerFactor13

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Lower

/-! A strictly positive mass on every admissible labeled pattern.
The joint denominator includes all 120 permutations with multiplicity. -/

set_option maxHeartbeats 12000000
set_option maxRecDepth 8000

theorem support_all : ∀ a b e, supportedAt sample a b e := by
  intro a b e
  cases a <;> cases b <;> cases e
  · exact support000
  · exact support001
  · exact support002
  · exact support010
  · exact support011
  · exact support012
  · exact support020
  · exact support021
  · exact support022
  · exact support100
  · exact support101
  · exact support102
  · exact support110
  · exact support111
  · exact support112
  · exact support120
  · exact support121
  · exact support122
  · exact support200
  · exact support201
  · exact support202
  · exact support210
  · exact support211
  · exact support212
  · exact support220
  · exact support221
  · exact support222

theorem symmetry_all : ∀ a b e, symmetricAt sample a b e := by
  intro a b e
  cases a <;> cases b <;> cases e
  · exact symmetry000
  · exact symmetry001
  · exact symmetry002
  · exact symmetry010
  · exact symmetry011
  · exact symmetry012
  · exact symmetry020
  · exact symmetry021
  · exact symmetry022
  · exact symmetry100
  · exact symmetry101
  · exact symmetry102
  · exact symmetry110
  · exact symmetry111
  · exact symmetry112
  · exact symmetry120
  · exact symmetry121
  · exact symmetry122
  · exact symmetry200
  · exact symmetry201
  · exact symmetry202
  · exact symmetry210
  · exact symmetry211
  · exact symmetry212
  · exact symmetry220
  · exact symmetry221
  · exact symmetry222

theorem degree_all : ∀ a b e, degreeAt sample 4280427 12500000 a b e := by
  intro a b e
  cases a <;> cases b <;> cases e
  · exact degree000
  · exact degree001
  · exact degree002
  · exact degree010
  · exact degree011
  · exact degree012
  · exact degree020
  · exact degree021
  · exact degree022
  · exact degree100
  · exact degree101
  · exact degree102
  · exact degree110
  · exact degree111
  · exact degree112
  · exact degree120
  · exact degree121
  · exact degree122
  · exact degree200
  · exact degree201
  · exact degree202
  · exact degree210
  · exact degree211
  · exact degree212
  · exact degree220
  · exact degree221
  · exact degree222

theorem normalized : mass sample = norm := by
  simp only [mass, Four.sum3,
    marginal000, marginal001, marginal002,
    marginal010, marginal011, marginal012,
    marginal020, marginal021, marginal022,
    marginal100, marginal101, marginal102,
    marginal110, marginal111, marginal112,
    marginal120, marginal121, marginal122,
    marginal200, marginal201, marginal202,
    marginal210, marginal211, marginal212,
    marginal220, marginal221, marginal222]
  decide +kernel

theorem inductionThree : induction3 sample 4280427 12500000 := by decide +kernel

theorem inductionFour : induction4 sample 4280427 12500000 := by decide +kernel

theorem exact_sample : Feasible sample 4280427 12500000 norm :=
  ⟨by decide, normalized, support_all, symmetry_all, degree_all,
    inductionThree, inductionFour, psd0, psd1, psd4, psd5, psd8, psd13⟩

theorem obstruction :
    ∃ w n, Feasible w 4280427 12500000 n ∧ (12500000 : ℤ) < 3 * 4280427 :=
  ⟨sample, norm, exact_sample, by decide⟩

theorem grid_position : (342434 : ℤ) * 12500000 < 4280427 * 1000000 ∧
    (4280427 : ℤ) * 1000000 < 342435 * 12500000 := by decide

end Chc.Lower
