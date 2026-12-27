import Mathlib
import EffectivePCFAndArborealGalois.AbsoluteImages
import EffectivePCFAndArborealGalois.ChebyshevPrimes
import EffectivePCFAndArborealGalois.CriticalEscape
import EffectivePCFAndArborealGalois.CriticalValueHeight
import EffectivePCFAndArborealGalois.IterateResultants
import EffectivePCFAndArborealGalois.RamificationWalls
import EffectivePCFAndArborealGalois.SymmetricLeaves

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectivePCFAndArborealGalois

theorem concrete_images :
    SquareClassCriterion.Full 0 1 0 ∧ SquareClassCriterion.Full 0 2 0 ∧
      SquareClassCriterion.Full (1/2) (3/4) 0 :=
  ⟨StollCongruences.plus_one, StollCongruences.plus_two, SylvesterOrbit.odoni⟩

theorem uniform_decay {m k a : ℚ} (h : SquareClassCriterion.Full m k a) (n : ℕ) :
    (Nat.card {w : (PreimageAction.action m k a n).range //
      ∃ v, BinaryPortraits.move n w.val v = v} : ℝ) /
      Nat.card (PreimageAction.action m k a n).range ≤ 2 / ((n : ℝ) + 2) := by
  have he := MonoidHom.range_eq_top.mpr (h n).2
  have eq : Nat.card {w : (PreimageAction.action m k a n).range //
      ∃ v, BinaryPortraits.move n w.val v = v} =
      Nat.card {w : BinaryPortraits.W n // ∃ v, BinaryPortraits.move n w v = v} := by
    apply Nat.card_congr
    exact ⟨fun w => ⟨w.val.val,w.property⟩,
      fun w => ⟨⟨w.val, by rw [he]; trivial⟩,w.property⟩, fun _ => rfl, fun _ => rfl⟩
  rw [eq, he, Subgroup.card_top, ← FixedLeaves.exact_proportion]
  exact (FixedLeaves.bounds n).2

theorem degree_two (c : ℚ) : CriticalDenominators.PCF 2 c ↔ c = 0 ∨ c = -1 ∨ c = -2 := by
  simpa using (CriticalEscape.classification (c := c) (by decide : 2 ≤ 2))

theorem even_degree (c : ℚ) {d : ℕ} (hd : 4 ≤ d) (he : Even d) :
    CriticalDenominators.PCF d c ↔ c = 0 ∨ c = -1 := by
  rw [CriticalEscape.classification (by omega)]
  simp [he, show d ≠ 2 by omega]

theorem odd_degree (c : ℚ) {d : ℕ} (hd : 3 ≤ d) (ho : Odd d) :
    CriticalDenominators.PCF d c ↔ c = 0 := by
  rw [CriticalEscape.classification (by omega)]
  simp [show ¬Even d from Nat.not_even_iff_odd.mpr ho, show d ≠ 2 by omega]

end EffectivePCFAndArborealGalois

#print axioms EffectivePCFAndArborealGalois.concrete_images
#print axioms EffectivePCFAndArborealGalois.uniform_decay
#print axioms EffectivePCFAndArborealGalois.degree_two
#print axioms EffectivePCFAndArborealGalois.even_degree
#print axioms EffectivePCFAndArborealGalois.odd_degree
