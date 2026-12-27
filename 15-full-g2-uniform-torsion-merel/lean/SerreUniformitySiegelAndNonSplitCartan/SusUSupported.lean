import SerreUniformitySiegelAndNonSplitCartan.SusInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan
open Matrix
open scoped commutatorElement

variable {H : Subgroup IntegralGroup} {S : Finset Nat.Primes} {p : Nat.Primes}
  {e : Nat.Primes → ℕ}

/-- A lift in the determinant-one subgroup, with no constraint outside S. -/
def supportedLift (H : Subgroup IntegralGroup) (S : Finset Nat.Primes)
    (p : Nat.Primes) (x : LocalGroup p) : Prop :=
  ∃ h ∈ H, determinant h = 1 ∧ h p = x ∧ ∀ q ∈ S, q ≠ p → h q = 1

theorem supportedMul (x y : LocalGroup p) (hx : supportedLift H S p x)
    (hy : supportedLift H S p y) : supportedLift H S p (x * y) := by
  obtain ⟨a, ha, da, ea, sa⟩ := hx
  obtain ⟨b, hb, db, eb, sb⟩ := hy
  exact ⟨a*b, H.mul_mem ha hb, by rw [map_mul, da, db, one_mul],
    by rw [Pi.mul_apply, ea, eb], fun q hq hne => by
      rw [Pi.mul_apply, sa q hq hne, sb q hq hne, one_mul]⟩

theorem singleLevelLift (hp : p ∈ S)
    (hl : ∀ g : IntegralGroup, (∀ q ∈ S, reduction q (e q) g = 1) →
      ∃ h ∈ H, ∀ q ∈ S, h q = g q)
    (x : LocalGroup p) (hx : GeneralLinearGroup.map (PadicInt.toZModPow (e p)) x = 1) :
    ∃ h ∈ H, h p = x ∧ ∀ q ∈ S, q ≠ p → h q = 1 := by
  have hs : ∀ q ∈ S, reduction q (e q) (Pi.mulSingle p x) = 1 := by
    intro q _
    change GeneralLinearGroup.map (PadicInt.toZModPow (e q)) ((Pi.mulSingle p x) q) = 1
    by_cases hqp : q = p
    · subst q
      rw [Pi.mulSingle_eq_same]
      exact hx
    · rw [Pi.mulSingle_eq_of_ne hqp, map_one]
  obtain ⟨a, ha, ea⟩ := hl _ hs
  exact ⟨a, ha, (ea p hp).trans (Pi.mulSingle_eq_same p x), fun q hq hqp =>
    (ea q hq).trans (Pi.mulSingle_eq_of_ne hqp x)⟩

theorem supportedComm (hp : p ∈ S)
    (hl : ∀ g : IntegralGroup, (∀ q ∈ S, reduction q (e q) g = 1) →
      ∃ h ∈ H, ∀ q ∈ S, h q = g q)
    (x y : LocalGroup p) (hx : GeneralLinearGroup.map (PadicInt.toZModPow (e p)) x = 1)
    (hy : GeneralLinearGroup.map (PadicInt.toZModPow (e p)) y = 1) :
    supportedLift H S p ⁅x,y⁆ := by
  obtain ⟨a, ha, ea, sa⟩ := singleLevelLift hp hl x hx
  obtain ⟨b, hb, eb, sb⟩ := singleLevelLift hp hl y hy
  refine ⟨⁅a,b⁆, ?_, ?_, ?_, ?_⟩
  · rw [commutatorElement_def]
    exact H.mul_mem (H.mul_mem (H.mul_mem ha hb) (H.inv_mem ha)) (H.inv_mem hb)
  · rw [map_commutatorElement, commutatorElement_def, mul_right_comm,
      mul_inv_cancel_right, mul_inv_cancel]
  · simp only [commutatorElement_def, Pi.mul_apply, Pi.inv_apply, ea, eb]
  · intro q hq hne
    simp [commutatorElement_def, sa q hq hne, sb q hq hne]

end SerreUniformitySiegelAndNonSplitCartan
