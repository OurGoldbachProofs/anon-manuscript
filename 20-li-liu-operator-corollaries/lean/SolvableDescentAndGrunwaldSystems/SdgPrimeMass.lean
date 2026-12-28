import SolvableDescentAndGrunwaldSystems.SdgInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

variable {gate : ℕ → Prop} {d D a b : ℕ} {s : ℝ}

theorem endpoint_gain (h : EffectiveGRHShortWindow gate d D s)
    (ha : 2 ≤ a) (hab : a ≤ b)
    (hg : chebError d D s a + chebError d D s b < (b : ℝ) - a) :
    s * primeMass gate a < s * primeMass gate b := by
  have h₁ := (abs_le.mp (h a ha)).2
  have h₂ := (abs_le.mp (h b (ha.trans hab))).1
  linarith

theorem unchanged_mass (h : a ≤ b)
    (he : ∀ p, a < p → p ≤ b → Nat.Prime p → ¬ gate p) :
    primeMass gate a = primeMass gate b := by
  classical
  unfold primeMass
  apply Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right h 1))
  intro p hp hn
  simp only [Finset.mem_range] at hp hn
  exact ite_eq_right (fun hh => he p (by omega) (by omega) hh.1 hh.2)

end SolvableDescentAndGrunwaldSystems
