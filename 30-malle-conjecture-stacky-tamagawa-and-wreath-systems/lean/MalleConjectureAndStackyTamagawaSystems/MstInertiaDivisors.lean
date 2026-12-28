import MalleConjectureAndStackyTamagawaSystems.MstTameInertia
import Mathlib.Data.Nat.GCD.BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {m L d e : ℕ}

theorem smallerLift (h : inertiaLift m L d) (he : e ∣ d) : inertiaLift m L e := by
  obtain ⟨hm,x,hx,hc⟩ := h
  exact ⟨he.trans hm,x,hx,hc.of_dvd_left he⟩

theorem inertiaUnit (m L : ℕ) : inertiaLift m L 1 :=
  ⟨one_dvd _,0,by simp, Nat.coprime_one_left _⟩

theorem lcmLift (hm : 0 < m) (hd : inertiaLift m L d) (he : inertiaLift m L e) :
    inertiaLift m L (Nat.lcm d e) := by
  rw [inertiaCriterion _ _ _ hm] at *
  exact ⟨Nat.lcm_dvd hd.1 he.1,
    (hd.2.mul_left he.2).of_dvd_left (Nat.lcm_dvd_mul d e)⟩

theorem formalMaximumRealized (hm : 0 < m) :
    inertiaLift m L (Nat.gcd m L) ↔ (Nat.gcd m L).Coprime (m / Nat.gcd m L) := by
  rw [inertiaCriterion _ _ _ hm, and_iff_right (Nat.gcd_dvd_left _ _)]

end MalleConjectureAndStackyTamagawaSystems
