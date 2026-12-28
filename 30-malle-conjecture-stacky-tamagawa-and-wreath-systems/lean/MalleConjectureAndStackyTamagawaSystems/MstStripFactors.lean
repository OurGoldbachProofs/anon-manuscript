import MalleConjectureAndStackyTamagawaSystems.MstInertiaDivisors

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

/-- Remove every prime factor of c, including higher powers in n. -/
noncomputable def stripFactors (c n k : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) id (fun _ f t => f (t / Nat.gcd t c)) k n

theorem stripSuccessor (c n k : ℕ) :
    stripFactors c n (k+1) = stripFactors c (n / Nat.gcd n c) k := rfl

theorem stripDivides (c n k : ℕ) : stripFactors c n k ∣ n := by
  induction k generalizing n with
  | zero => exact dvd_refl _
  | succ k ih =>
    exact (ih _).trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))

theorem stripDominates {c n d : ℕ} (h : d ∣ n) (hd : d.Coprime c) (k : ℕ) :
    d ∣ stripFactors c n k := by
  induction k generalizing n with
  | zero => exact h
  | succ k ih =>
    apply ih
    rw [Nat.dvd_div_iff_mul_dvd (Nat.gcd_dvd_left _ _)]
    exact (hd.of_dvd_right (Nat.gcd_dvd_right n c)).symm.mul_dvd_of_dvd_of_dvd
      (Nat.gcd_dvd_left n c) h

end MalleConjectureAndStackyTamagawaSystems
