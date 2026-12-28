import MalleConjectureAndStackyTamagawaSystems.MstFormalGap

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

theorem liftJumpIff {m L : ℕ} (hm : 0 < m) :
    1 < liftMaximum m L ↔
      ∃ r, Nat.Prime r ∧ r ∣ m ∧ ¬ r ∣ m / Nat.gcd m L := by
  constructor
  · intro h
    obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd (by omega : liftMaximum m L ≠ 1)
    obtain ⟨h1,h2⟩ := (inertiaCriterion m L _ hm).1 (maximumAttained hm L)
    exact ⟨r,hr,hd.trans h1,hr.coprime_iff_not_dvd.1 (h2.of_dvd_left hd)⟩
  · rintro ⟨r,hr,hd,hnd⟩
    exact lt_of_lt_of_le hr.one_lt (liftMaximumBound hm
      ((inertiaCriterion _ _ r hm).2 ⟨hd,hr.coprime_iff_not_dvd.2 hnd⟩))

end MalleConjectureAndStackyTamagawaSystems
