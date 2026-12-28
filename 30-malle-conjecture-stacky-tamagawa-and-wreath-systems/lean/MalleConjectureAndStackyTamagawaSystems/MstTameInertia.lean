import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

/-- In additive cyclic coordinates, an inertia image x is killed by L
and still generates the quotient of order d. -/
def inertiaLift (m L d : ℕ) : Prop :=
  d ∣ m ∧ ∃ x : ℕ, m ∣ L * x ∧ Nat.Coprime d x

theorem killedIff (m L x : ℕ) (hm : 0 < m) :
    m ∣ L * x ↔ m / Nat.gcd m L ∣ x := by
  rw [Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left m L) (Nat.gcd_pos_of_pos_left L hm),
      Nat.dvd_gcd_mul_iff_dvd_mul]

theorem inertiaCriterion (m L d : ℕ) (hm : 0 < m) :
    inertiaLift m L d ↔ d ∣ m ∧ Nat.Coprime d (m / Nat.gcd m L) := by
  refine and_congr_right fun _ => ⟨?_, fun h => ⟨_,(killedIff m L _ hm).2 (dvd_refl _),h⟩⟩
  rintro ⟨x,h,hx⟩
  exact hx.of_dvd_right ((killedIff m L x hm).1 h)

theorem inertiaDivides {m L d : ℕ} (h : inertiaLift m L d) : d ∣ Nat.gcd m L := by
  obtain ⟨hm,x,hx,hc⟩ := h
  exact Nat.dvd_gcd hm (hc.dvd_of_dvd_mul_right (hm.trans hx))

end MalleConjectureAndStackyTamagawaSystems
