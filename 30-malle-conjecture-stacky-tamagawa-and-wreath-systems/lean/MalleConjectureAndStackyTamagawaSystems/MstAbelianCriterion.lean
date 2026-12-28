import MalleConjectureAndStackyTamagawaSystems.MstPrimeDetection
import MalleConjectureAndStackyTamagawaSystems.MstLiftJump

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {I : Type*} [Fintype I] (m : I → ℕ) (hm : ∀ i, 0 < m i)
include hm

theorem abelianPrimePower (L r t : ℕ) (hr : Nat.Prime r) :
    abelianLift m L (r ^ (t+1)) ↔ ∃ i, r ^ (t+1) ∣ liftMaximum (m i) L := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := singleFactorNecessary hr h
    exact ⟨i,(allLiftDegrees (hm i) _ _).1 hi⟩
  · rintro ⟨i,hi⟩
    exact factorLift i ((allLiftDegrees (hm i) _ _).2 hi)

theorem abelianJump (L : ℕ) :
    (∃ d, 1 < d ∧ abelianLift m L d) ↔ ∃ i, 1 < liftMaximum (m i) L := by
  constructor
  · rintro ⟨d,hd,h⟩
    obtain ⟨r,hr,he⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
    obtain ⟨i,hi⟩ := (abelianPrimePower m hm L r 0 hr).1
      (by simpa using abelianLiftDown h he)
    exact ⟨i,lt_of_lt_of_le hr.one_lt (Nat.le_of_dvd (liftMaximumPositive (hm i) L)
      (by simpa using hi))⟩
  · rintro ⟨i,hi⟩
    exact ⟨_,hi,factorLift i (maximumAttained (hm i) L)⟩

end MalleConjectureAndStackyTamagawaSystems
