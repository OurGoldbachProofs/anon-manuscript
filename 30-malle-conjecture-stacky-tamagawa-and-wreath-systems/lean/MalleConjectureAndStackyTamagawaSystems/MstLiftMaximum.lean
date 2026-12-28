import MalleConjectureAndStackyTamagawaSystems.MstStripTermination

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

/-- Largest degree of a common cyclic quotient allowed by inertia. -/
noncomputable def liftMaximum (m L : ℕ) : ℕ :=
  stripFactors (m / Nat.gcd m L) (Nat.gcd m L) (Nat.gcd m L)

theorem maximumAttained {m : ℕ} (hm : 0 < m) (L : ℕ) : inertiaLift m L (liftMaximum m L) := by
  rw [inertiaCriterion _ _ _ hm]
  exact ⟨(stripDivides _ _ _).trans (Nat.gcd_dvd_left _ _),
    stripCoprime _ _ _ (Nat.gcd_pos_of_pos_left L hm) le_rfl⟩

theorem allLiftDegrees {m : ℕ} (hm : 0 < m) (L d : ℕ) :
    inertiaLift m L d ↔ d ∣ liftMaximum m L := by
  constructor
  · intro h
    exact stripDominates (inertiaDivides h) ((inertiaCriterion m L d hm).1 h).2 _
  · exact smallerLift (maximumAttained hm L)

theorem liftMaximumPositive {m : ℕ} (hm : 0 < m) (L : ℕ) : 0 < liftMaximum m L :=
  Nat.pos_of_dvd_of_pos (maximumAttained hm L).1 hm

theorem liftMaximumBound {m L d : ℕ} (hm : 0 < m) (h : inertiaLift m L d) :
    d ≤ liftMaximum m L :=
  Nat.le_of_dvd (liftMaximumPositive hm L) ((allLiftDegrees hm L d).1 h)

end MalleConjectureAndStackyTamagawaSystems
