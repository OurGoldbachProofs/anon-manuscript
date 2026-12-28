import MalleConjectureAndStackyTamagawaSystems.MstPermTorsion
import MalleConjectureAndStackyTamagawaSystems.MstPermClasses

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {n p : ℕ} [NeZero n] [Fact p.Prime]

omit [Fact p.Prime] in
theorem cyclic_label_order {a : ZMod n} (he : n.minFac = p) :
    permIndex (Equiv.addLeft a) = n - n / p ↔ addOrderOf a = p := by
  simpa only [he] using cyclic_translation_extremal a

theorem cyclic_label_power (hd : p ∣ n) (u v : (ZMod p)ˣ) (k : ℕ) :
    powerConjugate (translationGroup (ZMod n))
      (Equiv.addLeft (cyclicTorsion n p u)) (Equiv.addLeft (cyclicTorsion n p v)) k ↔
      (k : ZMod p) * u.val = v.val := by
  rw [translation_powerConjugate_iff, cyclicTorsion_smul hd,
    (cyclicTorsion_injective hd).eq_iff, nsmul_eq_mul]

end MalleConjectureAndStackyTamagawaSystems
