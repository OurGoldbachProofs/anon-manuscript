import MalleConjectureAndStackyTamagawaSystems.MstReciprocitySign

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

theorem wangEightTotal : ∑ a ∈ Finset.range 8, wangSign a = 0 := by
  decide +kernel

theorem wangSixteenTotal : ∑ a ∈ Finset.range 16, wangSign a = 0 := by
  decide +kernel

theorem wangEightForbidden :
    ∑ a ∈ Finset.range 8 with Nat.Coprime a 8, (1 + wangSign a) / 2 = 0 := by
  decide +kernel

theorem wangSixteenForbidden :
    ∑ a ∈ Finset.range 16 with Nat.Coprime a 16, (1 + wangSign a) / 2 = 0 := by
  decide +kernel

end MalleConjectureAndStackyTamagawaSystems
