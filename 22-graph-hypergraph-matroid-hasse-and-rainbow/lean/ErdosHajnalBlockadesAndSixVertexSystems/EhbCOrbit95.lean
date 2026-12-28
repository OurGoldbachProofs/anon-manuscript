import ErdosHajnalBlockadesAndSixVertexSystems.EhbCTables

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

/-- Column images of the five-vertex base 95 in binary order. -/
def tape5_95 : List Nat :=
  [5960368223, 5960369247, 5020845215, 5020845279, 5019010223, 3963880687, 3963880695,
    3963880703, 4989650095, 3934520559, 3934520567, 3934520575, 5002495419, 2892236283,
    2892236285, 2892236287, 5442667957, 3582201067, 2642676973, 2642676975, 2774797689,
    2774797691, 2774797693, 2774797695, 2745437561, 2745437563, 2745437565, 2745437567,
    1818758650, 1818758651, 1818758654, 1818758655]

theorem column5_95 : rowCheck 5 95 table6 tape5_95 = true := by
  decide +kernel

end Ehb
