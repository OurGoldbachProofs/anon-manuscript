import MalleConjectureAndStackyTamagawaSystems.MstLiftMaximum
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

theorem inertiaParity {a b x : ℕ} (h : a < b) (hx : 2 ^ b ∣ 2 ^ a * x) : 2 ∣ x := by
  have hd : 2 ^ a * 2 ∣ 2 ^ a * x := by
    rw [← pow_succ]
    exact (Nat.pow_dvd_pow 2 h).trans hx
  exact Nat.dvd_of_mul_dvd_mul_left (by positivity) hd

theorem dyadicLiftOdd {a b d : ℕ} (h : a < b) (hd : inertiaLift (2 ^ b) (2 ^ a) d) :
    ¬ 2 ∣ d := by
  obtain ⟨_,x,hx,hc⟩ := hd
  intro he
  exact Nat.prime_two.not_dvd_one ((hc.gcd_eq_one) ▸ Nat.dvd_gcd he (inertiaParity h hx))

theorem dyadicCollapse {a b : ℕ} (h : a < b) : liftMaximum (2 ^ b) (2 ^ a) = 1 := by
  have hd := maximumAttained (m := 2 ^ b) (by positivity) (2 ^ a)
  have hc := Nat.prime_two.coprime_iff_not_dvd.2 (dyadicLiftOdd h hd)
  exact Nat.eq_one_of_dvd_one (by
    have e := (hc.symm.pow_right b).gcd_eq_one
    exact e ▸ Nat.dvd_gcd (dvd_refl _) hd.1)

end MalleConjectureAndStackyTamagawaSystems
