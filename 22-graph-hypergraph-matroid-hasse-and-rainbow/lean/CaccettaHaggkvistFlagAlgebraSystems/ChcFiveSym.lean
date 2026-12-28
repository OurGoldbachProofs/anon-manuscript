import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveSymOrbit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Five

abbrev testGroup0 (s : Score) : Prop :=
  orbit s .blank .blank .blank .blank .blank .blank .blank .blank .blank .blank < 0 ∧
  orbit s .blank .blank .blank .blank .blank .blank .blank .blank .blank .arrow < 0 ∧
  orbit s .blank .blank .blank .blank .blank .blank .blank .blank .arrow .arrow < 0 ∧
  orbit s .blank .blank .blank .blank .blank .blank .blank .blank .arrow .back < 0 ∧
  orbit s .blank .blank .blank .blank .blank .blank .blank .blank .back .back < 0 ∧
  orbit s .blank .blank .blank .blank .blank .blank .blank .arrow .arrow .arrow < 0 ∧
  orbit s .blank .blank .blank .blank .blank .blank .arrow .blank .arrow .arrow < 0 ∧
  orbit s .blank .blank .blank .blank .blank .blank .arrow .blank .arrow .back < 0 ∧
  orbit s .blank .blank .blank .blank .blank .blank .arrow .blank .back .back < 0 ∧
  orbit s .blank .blank .blank .blank .blank .blank .arrow .arrow .blank .blank < 0

abbrev testGroup1 (s : Score) : Prop :=
  orbit s .blank .blank .blank .blank .blank .blank .arrow .arrow .blank .arrow < 0 ∧
  orbit s .blank .blank .blank .blank .blank .blank .arrow .arrow .arrow .blank < 0 ∧
  orbit s .blank .blank .blank .blank .blank .blank .arrow .arrow .arrow .arrow < 0 ∧
  orbit s .blank .blank .blank .blank .blank .blank .arrow .arrow .arrow .back < 0 ∧
  orbit s .blank .blank .blank .blank .blank .blank .arrow .arrow .back .blank < 0 ∧
  orbit s .blank .blank .blank .blank .blank .blank .arrow .arrow .back .back < 0 ∧
  orbit s .blank .blank .blank .blank .blank .blank .back .blank .back .back < 0 ∧
  orbit s .blank .blank .blank .blank .blank .blank .back .arrow .arrow .blank < 0 ∧
  orbit s .blank .blank .blank .blank .blank .blank .back .arrow .arrow .arrow < 0 ∧
  orbit s .blank .blank .blank .blank .blank .blank .back .arrow .arrow .back < 0

abbrev testGroup2 (s : Score) : Prop :=
  orbit s .blank .blank .blank .blank .blank .blank .back .arrow .back .back < 0 ∧
  orbit s .blank .blank .blank .blank .blank .arrow .arrow .arrow .arrow .blank < 0 ∧
  orbit s .blank .blank .blank .blank .blank .arrow .arrow .arrow .arrow .arrow < 0 ∧
  orbit s .blank .blank .blank .blank .blank .arrow .arrow .arrow .back .blank < 0 ∧
  orbit s .blank .blank .blank .blank .blank .arrow .arrow .arrow .back .back < 0 ∧
  orbit s .blank .blank .blank .blank .blank .arrow .arrow .back .back .blank < 0 ∧
  orbit s .blank .blank .blank .blank .blank .arrow .arrow .back .back .arrow < 0 ∧
  orbit s .blank .blank .blank .blank .blank .arrow .back .arrow .back .back < 0 ∧
  orbit s .blank .blank .blank .blank .blank .arrow .back .back .arrow .blank < 0 ∧
  orbit s .blank .blank .blank .blank .blank .arrow .back .back .back .back < 0

abbrev testGroup3 (s : Score) : Prop :=
  orbit s .blank .blank .blank .blank .blank .back .back .back .back .arrow < 0 ∧
  orbit s .blank .blank .blank .blank .arrow .arrow .arrow .arrow .arrow .arrow < 0 ∧
  orbit s .blank .blank .blank .arrow .blank .blank .arrow .blank .arrow .arrow < 0 ∧
  orbit s .blank .blank .blank .arrow .blank .blank .arrow .blank .arrow .back < 0 ∧
  orbit s .blank .blank .blank .arrow .blank .blank .arrow .blank .back .back < 0 ∧
  orbit s .blank .blank .blank .arrow .blank .blank .arrow .arrow .blank .blank < 0 ∧
  orbit s .blank .blank .blank .arrow .blank .blank .arrow .arrow .blank .arrow < 0 ∧
  orbit s .blank .blank .blank .arrow .blank .blank .arrow .arrow .blank .back < 0 ∧
  orbit s .blank .blank .blank .arrow .blank .blank .arrow .arrow .arrow .blank < 0 ∧
  orbit s .blank .blank .blank .arrow .blank .blank .arrow .arrow .arrow .arrow < 0

abbrev testGroup4 (s : Score) : Prop :=
  orbit s .blank .blank .blank .arrow .blank .blank .arrow .arrow .arrow .back < 0 ∧
  orbit s .blank .blank .blank .arrow .blank .blank .arrow .arrow .back .blank < 0 ∧
  orbit s .blank .blank .blank .arrow .blank .blank .arrow .arrow .back .back < 0 ∧
  orbit s .blank .blank .blank .arrow .blank .blank .back .blank .back .back < 0 ∧
  orbit s .blank .blank .blank .arrow .blank .blank .back .arrow .blank .blank < 0 ∧
  orbit s .blank .blank .blank .arrow .blank .blank .back .arrow .blank .arrow < 0 ∧
  orbit s .blank .blank .blank .arrow .blank .blank .back .arrow .blank .back < 0 ∧
  orbit s .blank .blank .blank .arrow .blank .blank .back .arrow .arrow .blank < 0 ∧
  orbit s .blank .blank .blank .arrow .blank .blank .back .arrow .arrow .arrow < 0 ∧
  orbit s .blank .blank .blank .arrow .blank .blank .back .arrow .arrow .back < 0

abbrev testGroup5 (s : Score) : Prop :=
  orbit s .blank .blank .blank .arrow .blank .blank .back .arrow .back .blank < 0 ∧
  orbit s .blank .blank .blank .arrow .blank .blank .back .arrow .back .back < 0 ∧
  orbit s .blank .blank .blank .arrow .blank .arrow .blank .arrow .arrow .blank < 0 ∧
  orbit s .blank .blank .blank .arrow .blank .arrow .blank .arrow .arrow .arrow < 0 ∧
  orbit s .blank .blank .blank .arrow .blank .arrow .blank .arrow .back .blank < 0 ∧
  orbit s .blank .blank .blank .arrow .blank .arrow .blank .arrow .back .back < 0 ∧
  orbit s .blank .blank .blank .arrow .blank .arrow .blank .back .back .blank < 0 ∧
  orbit s .blank .blank .blank .arrow .blank .arrow .blank .back .back .arrow < 0 ∧
  orbit s .blank .blank .blank .arrow .blank .arrow .arrow .arrow .arrow .blank < 0 ∧
  orbit s .blank .blank .blank .arrow .blank .arrow .arrow .arrow .arrow .arrow < 0

abbrev testGroup6 (s : Score) : Prop :=
  orbit s .blank .blank .blank .arrow .blank .arrow .arrow .arrow .arrow .back < 0 ∧
  orbit s .blank .blank .blank .arrow .blank .arrow .arrow .arrow .back .blank < 0 ∧
  orbit s .blank .blank .blank .arrow .blank .arrow .arrow .arrow .back .back < 0 ∧
  orbit s .blank .blank .blank .arrow .blank .arrow .arrow .back .blank .blank < 0 ∧
  orbit s .blank .blank .blank .arrow .blank .arrow .arrow .back .blank .arrow < 0 ∧
  orbit s .blank .blank .blank .arrow .blank .arrow .arrow .back .blank .back < 0 ∧
  orbit s .blank .blank .blank .arrow .blank .arrow .arrow .back .arrow .blank < 0 ∧
  orbit s .blank .blank .blank .arrow .blank .arrow .arrow .back .arrow .arrow < 0 ∧
  orbit s .blank .blank .blank .arrow .blank .arrow .arrow .back .back .blank < 0 ∧
  orbit s .blank .blank .blank .arrow .blank .arrow .arrow .back .back .arrow < 0

abbrev testGroup7 (s : Score) : Prop :=
  orbit s .blank .blank .blank .arrow .blank .arrow .arrow .back .back .back < 0 ∧
  orbit s .blank .blank .blank .arrow .blank .arrow .back .arrow .back .blank < 0 ∧
  orbit s .blank .blank .blank .arrow .blank .arrow .back .arrow .back .back < 0 ∧
  orbit s .blank .blank .blank .arrow .blank .arrow .back .back .blank .blank < 0 ∧
  orbit s .blank .blank .blank .arrow .blank .arrow .back .back .blank .back < 0 ∧
  orbit s .blank .blank .blank .arrow .blank .arrow .back .back .arrow .blank < 0 ∧
  orbit s .blank .blank .blank .arrow .blank .arrow .back .back .back .blank < 0 ∧
  orbit s .blank .blank .blank .arrow .blank .arrow .back .back .back .back < 0 ∧
  orbit s .blank .blank .blank .arrow .blank .back .blank .back .blank .blank < 0 ∧
  orbit s .blank .blank .blank .arrow .blank .back .blank .back .blank .arrow < 0

abbrev testGroup8 (s : Score) : Prop :=
  orbit s .blank .blank .blank .arrow .blank .back .blank .back .blank .back < 0 ∧
  orbit s .blank .blank .blank .arrow .blank .back .blank .back .arrow .blank < 0 ∧
  orbit s .blank .blank .blank .arrow .blank .back .blank .back .arrow .arrow < 0 ∧
  orbit s .blank .blank .blank .arrow .blank .back .blank .back .back .blank < 0 ∧
  orbit s .blank .blank .blank .arrow .blank .back .blank .back .back .arrow < 0 ∧
  orbit s .blank .blank .blank .arrow .blank .back .blank .back .back .back < 0 ∧
  orbit s .blank .blank .blank .arrow .blank .back .arrow .back .arrow .blank < 0 ∧
  orbit s .blank .blank .blank .arrow .blank .back .arrow .back .arrow .arrow < 0 ∧
  orbit s .blank .blank .blank .arrow .blank .back .arrow .back .back .blank < 0 ∧
  orbit s .blank .blank .blank .arrow .blank .back .arrow .back .back .arrow < 0

abbrev testGroup9 (s : Score) : Prop :=
  orbit s .blank .blank .blank .arrow .blank .back .back .back .back .blank < 0 ∧
  orbit s .blank .blank .blank .arrow .blank .back .back .back .back .arrow < 0 ∧
  orbit s .blank .blank .blank .arrow .blank .back .back .back .back .back < 0 ∧
  orbit s .blank .blank .blank .arrow .arrow .arrow .blank .arrow .blank .blank < 0 ∧
  orbit s .blank .blank .blank .arrow .arrow .arrow .blank .arrow .blank .arrow < 0 ∧
  orbit s .blank .blank .blank .arrow .arrow .arrow .blank .arrow .blank .back < 0 ∧
  orbit s .blank .blank .blank .arrow .arrow .arrow .blank .arrow .arrow .blank < 0 ∧
  orbit s .blank .blank .blank .arrow .arrow .arrow .blank .arrow .arrow .arrow < 0 ∧
  orbit s .blank .blank .blank .arrow .arrow .arrow .blank .arrow .arrow .back < 0 ∧
  orbit s .blank .blank .blank .arrow .arrow .arrow .blank .arrow .back .blank < 0

abbrev testGroup10 (s : Score) : Prop :=
  orbit s .blank .blank .blank .arrow .arrow .arrow .blank .arrow .back .back < 0 ∧
  orbit s .blank .blank .blank .arrow .arrow .arrow .arrow .arrow .blank .blank < 0 ∧
  orbit s .blank .blank .blank .arrow .arrow .arrow .arrow .arrow .blank .arrow < 0 ∧
  orbit s .blank .blank .blank .arrow .arrow .arrow .arrow .arrow .blank .back < 0 ∧
  orbit s .blank .blank .blank .arrow .arrow .arrow .arrow .arrow .arrow .blank < 0 ∧
  orbit s .blank .blank .blank .arrow .arrow .arrow .arrow .arrow .arrow .arrow < 0 ∧
  orbit s .blank .blank .blank .arrow .arrow .arrow .arrow .arrow .arrow .back < 0 ∧
  orbit s .blank .blank .blank .arrow .arrow .arrow .arrow .arrow .back .blank < 0 ∧
  orbit s .blank .blank .blank .arrow .arrow .arrow .arrow .arrow .back .back < 0 ∧
  orbit s .blank .blank .blank .arrow .arrow .arrow .back .arrow .blank .blank < 0

abbrev testGroup11 (s : Score) : Prop :=
  orbit s .blank .blank .blank .arrow .arrow .arrow .back .arrow .blank .back < 0 ∧
  orbit s .blank .blank .blank .arrow .arrow .arrow .back .arrow .back .blank < 0 ∧
  orbit s .blank .blank .blank .arrow .arrow .arrow .back .arrow .back .back < 0 ∧
  orbit s .blank .blank .blank .back .blank .blank .back .blank .back .back < 0 ∧
  orbit s .blank .blank .blank .back .blank .blank .back .arrow .arrow .blank < 0 ∧
  orbit s .blank .blank .blank .back .blank .blank .back .arrow .arrow .arrow < 0 ∧
  orbit s .blank .blank .blank .back .blank .blank .back .arrow .arrow .back < 0 ∧
  orbit s .blank .blank .blank .back .blank .blank .back .arrow .back .blank < 0 ∧
  orbit s .blank .blank .blank .back .blank .blank .back .arrow .back .back < 0 ∧
  orbit s .blank .blank .blank .back .blank .arrow .arrow .arrow .arrow .blank < 0

abbrev testGroup12 (s : Score) : Prop :=
  orbit s .blank .blank .blank .back .blank .arrow .arrow .arrow .arrow .arrow < 0 ∧
  orbit s .blank .blank .blank .back .blank .arrow .arrow .arrow .arrow .back < 0 ∧
  orbit s .blank .blank .blank .back .blank .arrow .arrow .arrow .back .blank < 0 ∧
  orbit s .blank .blank .blank .back .blank .arrow .arrow .arrow .back .back < 0 ∧
  orbit s .blank .blank .blank .back .blank .arrow .arrow .back .blank .blank < 0 ∧
  orbit s .blank .blank .blank .back .blank .arrow .arrow .back .blank .arrow < 0 ∧
  orbit s .blank .blank .blank .back .blank .arrow .arrow .back .arrow .blank < 0 ∧
  orbit s .blank .blank .blank .back .blank .arrow .arrow .back .arrow .arrow < 0 ∧
  orbit s .blank .blank .blank .back .blank .arrow .arrow .back .back .blank < 0 ∧
  orbit s .blank .blank .blank .back .blank .arrow .arrow .back .back .arrow < 0

abbrev testGroup13 (s : Score) : Prop :=
  orbit s .blank .blank .blank .back .blank .arrow .arrow .back .back .back < 0 ∧
  orbit s .blank .blank .blank .back .blank .arrow .back .arrow .back .blank < 0 ∧
  orbit s .blank .blank .blank .back .blank .arrow .back .arrow .back .back < 0 ∧
  orbit s .blank .blank .blank .back .blank .arrow .back .back .blank .blank < 0 ∧
  orbit s .blank .blank .blank .back .blank .arrow .back .back .blank .back < 0 ∧
  orbit s .blank .blank .blank .back .blank .arrow .back .back .arrow .blank < 0 ∧
  orbit s .blank .blank .blank .back .blank .arrow .back .back .back .blank < 0 ∧
  orbit s .blank .blank .blank .back .blank .arrow .back .back .back .back < 0 ∧
  orbit s .blank .blank .blank .back .blank .back .blank .back .back .blank < 0 ∧
  orbit s .blank .blank .blank .back .blank .back .blank .back .back .arrow < 0

abbrev testGroup14 (s : Score) : Prop :=
  orbit s .blank .blank .blank .back .blank .back .arrow .back .arrow .blank < 0 ∧
  orbit s .blank .blank .blank .back .blank .back .arrow .back .arrow .arrow < 0 ∧
  orbit s .blank .blank .blank .back .blank .back .arrow .back .back .blank < 0 ∧
  orbit s .blank .blank .blank .back .blank .back .arrow .back .back .arrow < 0 ∧
  orbit s .blank .blank .blank .back .blank .back .back .back .back .blank < 0 ∧
  orbit s .blank .blank .blank .back .blank .back .back .back .back .arrow < 0 ∧
  orbit s .blank .blank .blank .back .blank .back .back .back .back .back < 0 ∧
  orbit s .blank .blank .blank .back .arrow .arrow .blank .arrow .blank .arrow < 0 ∧
  orbit s .blank .blank .blank .back .arrow .arrow .blank .arrow .blank .back < 0 ∧
  orbit s .blank .blank .blank .back .arrow .arrow .blank .arrow .arrow .blank < 0

abbrev testGroup15 (s : Score) : Prop :=
  orbit s .blank .blank .blank .back .arrow .arrow .blank .arrow .arrow .arrow < 0 ∧
  orbit s .blank .blank .blank .back .arrow .arrow .blank .arrow .arrow .back < 0 ∧
  orbit s .blank .blank .blank .back .arrow .arrow .blank .arrow .back .blank < 0 ∧
  orbit s .blank .blank .blank .back .arrow .arrow .blank .arrow .back .back < 0 ∧
  orbit s .blank .blank .blank .back .arrow .arrow .arrow .arrow .blank .blank < 0 ∧
  orbit s .blank .blank .blank .back .arrow .arrow .arrow .arrow .blank .arrow < 0 ∧
  orbit s .blank .blank .blank .back .arrow .arrow .arrow .arrow .blank .back < 0 ∧
  orbit s .blank .blank .blank .back .arrow .arrow .arrow .arrow .arrow .blank < 0 ∧
  orbit s .blank .blank .blank .back .arrow .arrow .arrow .arrow .arrow .arrow < 0 ∧
  orbit s .blank .blank .blank .back .arrow .arrow .arrow .arrow .arrow .back < 0

abbrev testGroup16 (s : Score) : Prop :=
  orbit s .blank .blank .blank .back .arrow .arrow .arrow .arrow .back .blank < 0 ∧
  orbit s .blank .blank .blank .back .arrow .arrow .arrow .arrow .back .back < 0 ∧
  orbit s .blank .blank .blank .back .arrow .arrow .back .arrow .blank .blank < 0 ∧
  orbit s .blank .blank .blank .back .arrow .arrow .back .arrow .blank .back < 0 ∧
  orbit s .blank .blank .blank .back .arrow .arrow .back .arrow .back .blank < 0 ∧
  orbit s .blank .blank .blank .back .arrow .arrow .back .arrow .back .back < 0 ∧
  orbit s .blank .blank .arrow .arrow .blank .arrow .arrow .arrow .arrow .blank < 0 ∧
  orbit s .blank .blank .arrow .arrow .blank .arrow .arrow .arrow .arrow .arrow < 0 ∧
  orbit s .blank .blank .arrow .arrow .blank .arrow .arrow .arrow .back .blank < 0 ∧
  orbit s .blank .blank .arrow .arrow .blank .arrow .arrow .arrow .back .back < 0

abbrev testGroup17 (s : Score) : Prop :=
  orbit s .blank .blank .arrow .arrow .blank .arrow .arrow .back .back .blank < 0 ∧
  orbit s .blank .blank .arrow .arrow .blank .arrow .arrow .back .back .arrow < 0 ∧
  orbit s .blank .blank .arrow .arrow .blank .arrow .back .arrow .back .blank < 0 ∧
  orbit s .blank .blank .arrow .arrow .blank .arrow .back .arrow .back .back < 0 ∧
  orbit s .blank .blank .arrow .arrow .blank .arrow .back .back .arrow .blank < 0 ∧
  orbit s .blank .blank .arrow .arrow .blank .arrow .back .back .back .blank < 0 ∧
  orbit s .blank .blank .arrow .arrow .blank .arrow .back .back .back .back < 0 ∧
  orbit s .blank .blank .arrow .arrow .blank .back .back .back .back .blank < 0 ∧
  orbit s .blank .blank .arrow .arrow .blank .back .back .back .back .arrow < 0 ∧
  orbit s .blank .blank .arrow .arrow .arrow .blank .arrow .blank .arrow .arrow < 0

abbrev testGroup18 (s : Score) : Prop :=
  orbit s .blank .blank .arrow .arrow .arrow .blank .arrow .blank .arrow .back < 0 ∧
  orbit s .blank .blank .arrow .arrow .arrow .blank .arrow .blank .back .back < 0 ∧
  orbit s .blank .blank .arrow .arrow .arrow .blank .arrow .arrow .blank .blank < 0 ∧
  orbit s .blank .blank .arrow .arrow .arrow .blank .arrow .arrow .blank .arrow < 0 ∧
  orbit s .blank .blank .arrow .arrow .arrow .blank .arrow .arrow .blank .back < 0 ∧
  orbit s .blank .blank .arrow .arrow .arrow .blank .arrow .arrow .arrow .blank < 0 ∧
  orbit s .blank .blank .arrow .arrow .arrow .blank .arrow .arrow .arrow .arrow < 0 ∧
  orbit s .blank .blank .arrow .arrow .arrow .blank .arrow .arrow .arrow .back < 0 ∧
  orbit s .blank .blank .arrow .arrow .arrow .blank .arrow .arrow .back .blank < 0 ∧
  orbit s .blank .blank .arrow .arrow .arrow .blank .arrow .arrow .back .back < 0

abbrev testGroup19 (s : Score) : Prop :=
  orbit s .blank .blank .arrow .arrow .arrow .blank .back .blank .back .arrow < 0 ∧
  orbit s .blank .blank .arrow .arrow .arrow .blank .back .blank .back .back < 0 ∧
  orbit s .blank .blank .arrow .arrow .arrow .blank .back .arrow .blank .blank < 0 ∧
  orbit s .blank .blank .arrow .arrow .arrow .blank .back .arrow .blank .arrow < 0 ∧
  orbit s .blank .blank .arrow .arrow .arrow .blank .back .arrow .blank .back < 0 ∧
  orbit s .blank .blank .arrow .arrow .arrow .blank .back .arrow .back .blank < 0 ∧
  orbit s .blank .blank .arrow .arrow .arrow .blank .back .arrow .back .back < 0 ∧
  orbit s .blank .blank .arrow .arrow .arrow .blank .back .back .blank .blank < 0 ∧
  orbit s .blank .blank .arrow .arrow .arrow .blank .back .back .blank .arrow < 0 ∧
  orbit s .blank .blank .arrow .arrow .arrow .blank .back .back .blank .back < 0

abbrev testGroup20 (s : Score) : Prop :=
  orbit s .blank .blank .arrow .arrow .arrow .blank .back .back .back .blank < 0 ∧
  orbit s .blank .blank .arrow .arrow .arrow .blank .back .back .back .arrow < 0 ∧
  orbit s .blank .blank .arrow .arrow .arrow .blank .back .back .back .back < 0 ∧
  orbit s .blank .blank .arrow .arrow .arrow .arrow .arrow .blank .arrow .blank < 0 ∧
  orbit s .blank .blank .arrow .arrow .arrow .arrow .arrow .blank .arrow .arrow < 0 ∧
  orbit s .blank .blank .arrow .arrow .arrow .arrow .arrow .blank .arrow .back < 0 ∧
  orbit s .blank .blank .arrow .arrow .arrow .arrow .arrow .blank .back .blank < 0 ∧
  orbit s .blank .blank .arrow .arrow .arrow .arrow .arrow .blank .back .arrow < 0 ∧
  orbit s .blank .blank .arrow .arrow .arrow .arrow .arrow .blank .back .back < 0 ∧
  orbit s .blank .blank .arrow .arrow .arrow .arrow .arrow .arrow .arrow .blank < 0

abbrev testGroup21 (s : Score) : Prop :=
  orbit s .blank .blank .arrow .arrow .arrow .arrow .arrow .arrow .arrow .arrow < 0 ∧
  orbit s .blank .blank .arrow .arrow .arrow .arrow .arrow .arrow .back .blank < 0 ∧
  orbit s .blank .blank .arrow .arrow .arrow .arrow .arrow .arrow .back .back < 0 ∧
  orbit s .blank .blank .arrow .arrow .arrow .arrow .arrow .back .back .blank < 0 ∧
  orbit s .blank .blank .arrow .arrow .arrow .arrow .arrow .back .back .arrow < 0 ∧
  orbit s .blank .blank .arrow .arrow .arrow .arrow .back .blank .back .blank < 0 ∧
  orbit s .blank .blank .arrow .arrow .arrow .arrow .back .blank .back .back < 0 ∧
  orbit s .blank .blank .arrow .arrow .arrow .arrow .back .arrow .blank .blank < 0 ∧
  orbit s .blank .blank .arrow .arrow .arrow .arrow .back .arrow .blank .back < 0 ∧
  orbit s .blank .blank .arrow .arrow .arrow .arrow .back .arrow .back .blank < 0

abbrev testGroup22 (s : Score) : Prop :=
  orbit s .blank .blank .arrow .arrow .arrow .arrow .back .arrow .back .back < 0 ∧
  orbit s .blank .blank .arrow .arrow .arrow .arrow .back .back .blank .blank < 0 ∧
  orbit s .blank .blank .arrow .arrow .arrow .arrow .back .back .blank .back < 0 ∧
  orbit s .blank .blank .arrow .arrow .arrow .arrow .back .back .back .blank < 0 ∧
  orbit s .blank .blank .arrow .arrow .arrow .arrow .back .back .back .back < 0 ∧
  orbit s .blank .blank .arrow .arrow .arrow .back .back .blank .back .blank < 0 ∧
  orbit s .blank .blank .arrow .arrow .arrow .back .back .blank .back .arrow < 0 ∧
  orbit s .blank .blank .arrow .arrow .arrow .back .back .blank .back .back < 0 ∧
  orbit s .blank .blank .arrow .arrow .arrow .back .back .back .back .blank < 0 ∧
  orbit s .blank .blank .arrow .arrow .arrow .back .back .back .back .arrow < 0

abbrev testGroup23 (s : Score) : Prop :=
  orbit s .blank .blank .arrow .back .blank .arrow .back .arrow .back .blank < 0 ∧
  orbit s .blank .blank .arrow .back .blank .arrow .back .arrow .back .back < 0 ∧
  orbit s .blank .blank .arrow .back .blank .arrow .back .back .arrow .blank < 0 ∧
  orbit s .blank .blank .arrow .back .blank .arrow .back .back .back .blank < 0 ∧
  orbit s .blank .blank .arrow .back .blank .arrow .back .back .back .back < 0 ∧
  orbit s .blank .blank .arrow .back .blank .back .arrow .back .back .blank < 0 ∧
  orbit s .blank .blank .arrow .back .blank .back .back .back .back .blank < 0 ∧
  orbit s .blank .blank .arrow .back .blank .back .back .back .back .back < 0 ∧
  orbit s .blank .blank .arrow .back .arrow .blank .back .blank .back .back < 0 ∧
  orbit s .blank .blank .arrow .back .arrow .blank .back .arrow .blank .back < 0

abbrev testGroup24 (s : Score) : Prop :=
  orbit s .blank .blank .arrow .back .arrow .blank .back .arrow .back .blank < 0 ∧
  orbit s .blank .blank .arrow .back .arrow .blank .back .arrow .back .back < 0 ∧
  orbit s .blank .blank .arrow .back .arrow .arrow .arrow .blank .arrow .blank < 0 ∧
  orbit s .blank .blank .arrow .back .arrow .arrow .arrow .blank .arrow .back < 0 ∧
  orbit s .blank .blank .arrow .back .arrow .arrow .arrow .blank .back .blank < 0 ∧
  orbit s .blank .blank .arrow .back .arrow .arrow .arrow .blank .back .back < 0 ∧
  orbit s .blank .blank .arrow .back .arrow .arrow .arrow .arrow .blank .back < 0 ∧
  orbit s .blank .blank .arrow .back .arrow .arrow .arrow .arrow .arrow .blank < 0 ∧
  orbit s .blank .blank .arrow .back .arrow .arrow .arrow .arrow .arrow .back < 0 ∧
  orbit s .blank .blank .arrow .back .arrow .arrow .arrow .arrow .back .blank < 0

abbrev testGroup25 (s : Score) : Prop :=
  orbit s .blank .blank .arrow .back .arrow .arrow .arrow .arrow .back .back < 0 ∧
  orbit s .blank .blank .arrow .back .arrow .arrow .arrow .back .blank .blank < 0 ∧
  orbit s .blank .blank .arrow .back .arrow .arrow .arrow .back .blank .back < 0 ∧
  orbit s .blank .blank .arrow .back .arrow .arrow .arrow .back .arrow .blank < 0 ∧
  orbit s .blank .blank .arrow .back .arrow .arrow .arrow .back .back .blank < 0 ∧
  orbit s .blank .blank .arrow .back .arrow .arrow .arrow .back .back .back < 0 ∧
  orbit s .blank .blank .arrow .back .arrow .arrow .back .blank .back .blank < 0 ∧
  orbit s .blank .blank .arrow .back .arrow .arrow .back .blank .back .back < 0 ∧
  orbit s .blank .blank .arrow .back .arrow .arrow .back .arrow .back .blank < 0 ∧
  orbit s .blank .blank .arrow .back .arrow .arrow .back .arrow .back .back < 0

abbrev testGroup26 (s : Score) : Prop :=
  orbit s .blank .blank .arrow .back .arrow .arrow .back .back .blank .back < 0 ∧
  orbit s .blank .blank .arrow .back .arrow .arrow .back .back .back .blank < 0 ∧
  orbit s .blank .blank .arrow .back .arrow .arrow .back .back .back .back < 0 ∧
  orbit s .blank .blank .arrow .back .arrow .back .blank .blank .arrow .blank < 0 ∧
  orbit s .blank .blank .arrow .back .arrow .back .blank .blank .arrow .back < 0 ∧
  orbit s .blank .blank .arrow .back .arrow .back .arrow .blank .back .blank < 0 ∧
  orbit s .blank .blank .arrow .back .arrow .back .arrow .back .arrow .blank < 0 ∧
  orbit s .blank .blank .arrow .back .arrow .back .arrow .back .back .blank < 0 ∧
  orbit s .blank .blank .arrow .back .arrow .back .back .blank .back .back < 0 ∧
  orbit s .blank .blank .arrow .back .arrow .back .back .back .blank .back < 0

abbrev testGroup27 (s : Score) : Prop :=
  orbit s .blank .blank .arrow .back .arrow .back .back .back .back .blank < 0 ∧
  orbit s .blank .blank .arrow .back .arrow .back .back .back .back .back < 0 ∧
  orbit s .blank .blank .back .back .blank .back .back .back .back .blank < 0 ∧
  orbit s .blank .blank .back .back .blank .back .back .back .back .arrow < 0 ∧
  orbit s .blank .blank .back .back .arrow .arrow .arrow .blank .back .arrow < 0 ∧
  orbit s .blank .blank .back .back .arrow .arrow .arrow .blank .back .back < 0 ∧
  orbit s .blank .blank .back .back .arrow .arrow .arrow .arrow .arrow .blank < 0 ∧
  orbit s .blank .blank .back .back .arrow .arrow .arrow .arrow .arrow .arrow < 0 ∧
  orbit s .blank .blank .back .back .arrow .arrow .arrow .arrow .back .blank < 0 ∧
  orbit s .blank .blank .back .back .arrow .arrow .arrow .arrow .back .back < 0

abbrev testGroup28 (s : Score) : Prop :=
  orbit s .blank .blank .back .back .arrow .arrow .arrow .back .back .blank < 0 ∧
  orbit s .blank .blank .back .back .arrow .arrow .arrow .back .back .arrow < 0 ∧
  orbit s .blank .blank .back .back .arrow .arrow .back .blank .back .back < 0 ∧
  orbit s .blank .blank .back .back .arrow .arrow .back .arrow .back .blank < 0 ∧
  orbit s .blank .blank .back .back .arrow .arrow .back .arrow .back .back < 0 ∧
  orbit s .blank .blank .back .back .arrow .arrow .back .back .back .blank < 0 ∧
  orbit s .blank .blank .back .back .arrow .arrow .back .back .back .back < 0 ∧
  orbit s .blank .blank .back .back .arrow .back .back .back .back .blank < 0 ∧
  orbit s .blank .blank .back .back .arrow .back .back .back .back .arrow < 0 ∧
  orbit s .blank .arrow .arrow .arrow .arrow .arrow .arrow .blank .arrow .arrow < 0

abbrev testGroup29 (s : Score) : Prop :=
  orbit s .blank .arrow .arrow .arrow .arrow .arrow .arrow .blank .arrow .back < 0 ∧
  orbit s .blank .arrow .arrow .arrow .arrow .arrow .arrow .blank .back .back < 0 ∧
  orbit s .blank .arrow .arrow .arrow .arrow .arrow .arrow .arrow .arrow .arrow < 0 ∧
  orbit s .blank .arrow .arrow .arrow .arrow .arrow .back .blank .back .back < 0 ∧
  orbit s .blank .arrow .arrow .arrow .arrow .arrow .back .arrow .blank .back < 0 ∧
  orbit s .blank .arrow .arrow .arrow .arrow .arrow .back .arrow .back .blank < 0 ∧
  orbit s .blank .arrow .arrow .arrow .arrow .arrow .back .arrow .back .back < 0 ∧
  orbit s .blank .arrow .arrow .arrow .arrow .back .back .blank .back .arrow < 0 ∧
  orbit s .blank .arrow .arrow .arrow .arrow .back .back .blank .back .back < 0 ∧
  orbit s .blank .arrow .arrow .arrow .arrow .back .back .back .back .blank < 0

abbrev testGroup30 (s : Score) : Prop :=
  orbit s .blank .arrow .arrow .arrow .arrow .back .back .back .back .arrow < 0 ∧
  orbit s .blank .arrow .arrow .arrow .back .back .back .blank .arrow .arrow < 0 ∧
  orbit s .blank .arrow .arrow .arrow .back .back .back .blank .arrow .back < 0 ∧
  orbit s .blank .arrow .arrow .arrow .back .back .back .blank .back .back < 0 ∧
  orbit s .blank .arrow .arrow .arrow .back .back .back .arrow .arrow .arrow < 0 ∧
  orbit s .blank .arrow .arrow .back .arrow .arrow .back .blank .back .back < 0 ∧
  orbit s .blank .arrow .arrow .back .arrow .arrow .back .arrow .back .back < 0 ∧
  orbit s .blank .arrow .arrow .back .arrow .back .arrow .back .back .blank < 0 ∧
  orbit s .blank .arrow .arrow .back .arrow .back .back .blank .back .back < 0 ∧
  orbit s .blank .arrow .arrow .back .arrow .back .back .back .back .back < 0

abbrev testGroup31 (s : Score) : Prop :=
  orbit s .blank .arrow .arrow .back .back .back .back .blank .back .back < 0 ∧
  orbit s .blank .arrow .arrow .back .back .back .back .arrow .back .back < 0 ∧
  orbit s .blank .arrow .back .back .arrow .back .back .back .back .arrow < 0 ∧
  orbit s .blank .arrow .back .back .back .arrow .back .blank .back .back < 0 ∧
  orbit s .blank .arrow .back .back .back .back .back .back .back .arrow < 0 ∧
  orbit s .blank .back .back .back .back .back .back .arrow .arrow .arrow < 0 ∧
  orbit s .arrow .arrow .arrow .arrow .arrow .arrow .arrow .arrow .arrow .arrow < 0

def Negative (s : Score) : Prop :=
  testGroup0 s ∧
  testGroup1 s ∧
  testGroup2 s ∧
  testGroup3 s ∧
  testGroup4 s ∧
  testGroup5 s ∧
  testGroup6 s ∧
  testGroup7 s ∧
  testGroup8 s ∧
  testGroup9 s ∧
  testGroup10 s ∧
  testGroup11 s ∧
  testGroup12 s ∧
  testGroup13 s ∧
  testGroup14 s ∧
  testGroup15 s ∧
  testGroup16 s ∧
  testGroup17 s ∧
  testGroup18 s ∧
  testGroup19 s ∧
  testGroup20 s ∧
  testGroup21 s ∧
  testGroup22 s ∧
  testGroup23 s ∧
  testGroup24 s ∧
  testGroup25 s ∧
  testGroup26 s ∧
  testGroup27 s ∧
  testGroup28 s ∧
  testGroup29 s ∧
  testGroup30 s ∧
  testGroup31 s

end Chc.Five
