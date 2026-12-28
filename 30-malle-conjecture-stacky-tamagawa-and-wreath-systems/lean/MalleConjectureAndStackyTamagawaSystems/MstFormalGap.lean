import MalleConjectureAndStackyTamagawaSystems.MstLiftMaximum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {m L : ℕ}

theorem formalGapIff (hm : 0 < m) :
    liftMaximum m L < Nat.gcd m L ↔
      ∃ r, Nat.Prime r ∧ r ∣ Nat.gcd m L ∧ r ∣ m / Nat.gcd m L := by
  rw [← Nat.Prime.not_coprime_iff_dvd, ← formalMaximumRealized hm]
  constructor
  · exact fun h ht => (not_le_of_gt h) (liftMaximumBound hm ht)
  · intro h
    exact lt_of_le_of_ne
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left L hm) (inertiaDivides (maximumAttained hm L)))
      (fun e => h (e ▸ maximumAttained hm L))

theorem fullRetention (hm : 0 < m) (h : m ∣ L) : liftMaximum m L = m := by
  apply Nat.le_antisymm (Nat.le_of_dvd hm (maximumAttained hm L).1)
  exact liftMaximumBound hm ⟨dvd_refl _,1, by simpa using h, Nat.coprime_one_right _⟩

end MalleConjectureAndStackyTamagawaSystems
