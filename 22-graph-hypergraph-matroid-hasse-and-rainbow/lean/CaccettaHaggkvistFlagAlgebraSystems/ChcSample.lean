import CaccettaHaggkvistFlagAlgebraSystems.ChcDistribution0
import CaccettaHaggkvistFlagAlgebraSystems.ChcDistribution1
import CaccettaHaggkvistFlagAlgebraSystems.ChcDistribution2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

namespace Four

def sample : Dist
  | .blank, .blank, .blank => w000
  | .blank, .blank, .arrow => w001
  | .blank, .blank, .back => w002
  | .blank, .arrow, .blank => w010
  | .blank, .arrow, .arrow => w011
  | .blank, .arrow, .back => w012
  | .blank, .back, .blank => w020
  | .blank, .back, .arrow => w021
  | .blank, .back, .back => w022
  | .arrow, .blank, .blank => w100
  | .arrow, .blank, .arrow => w101
  | .arrow, .blank, .back => w102
  | .arrow, .arrow, .blank => w110
  | .arrow, .arrow, .arrow => w111
  | .arrow, .arrow, .back => w112
  | .arrow, .back, .blank => w120
  | .arrow, .back, .arrow => w121
  | .arrow, .back, .back => w122
  | .back, .blank, .blank => w200
  | .back, .blank, .arrow => w201
  | .back, .blank, .back => w202
  | .back, .arrow, .blank => w210
  | .back, .arrow, .arrow => w211
  | .back, .arrow, .back => w212
  | .back, .back, .blank => w220
  | .back, .back, .arrow => w221
  | .back, .back, .back => w222

def norm : ℤ := 53152896000000000000000

theorem full_support : supported sample := by
  unfold supported
  intro a
  cases a <;> decide +kernel

theorem exchange : symmetric sample := by
  unfold symmetric
  intro a
  cases a <;> decide +kernel

theorem normalize : weight sample = norm := by decide +kernel

theorem equalities : ∀ a b d, regularity sample 138419 400000 a b d = 0 := by
  decide +kernel

theorem induction_slacks : ∀ d, 0 ≤ induction3 sample 138419 400000 d := by decide +kernel

theorem determinant :
    edgeSurplus sample 138419 400000 ^ 2 ≤
      edgeMass sample * (edgeGap sample * 400000 ^ 2) := by decide +kernel

theorem arrow_mass : 0 < edgeMass sample := by decide +kernel

end Four

end Chc
