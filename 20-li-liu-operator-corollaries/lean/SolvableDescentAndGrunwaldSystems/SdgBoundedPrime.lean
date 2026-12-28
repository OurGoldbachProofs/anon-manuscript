import SolvableDescentAndGrunwaldSystems.SdgPrimeMass

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

variable {gate : ℕ → Prop} {d D a b : ℕ} {s : ℝ}

theorem bounded_prime (h : EffectiveGRHShortWindow gate d D s)
    (ha : 2 ≤ a) (hab : a ≤ b)
    (hg : chebError d D s a + chebError d D s b < (b : ℝ) - a) :
    ∃ p, a < p ∧ p ≤ b ∧ Nat.Prime p ∧ gate p := by
  by_contra! hn
  have hlt := endpoint_gain h ha hab hg
  rw [unchanged_mass hab hn] at hlt
  exact (lt_irrefl _ hlt)

theorem capped_prime {N : ℕ} {η : ℝ}
    (h : EffectiveGRHShortWindow gate d D s)
    (ha : 2 ≤ a) (hab : a ≤ b) (hb : (b : ℝ) ≤ (N : ℝ)^η)
    (hg : chebError d D s a + chebError d D s b < (b : ℝ) - a) :
    ∃ p : ℕ, a < p ∧ (p : ℝ) ≤ (N : ℝ)^η ∧ Nat.Prime p ∧ gate p := by
  obtain ⟨p,hp,hl,ht,hg'⟩ := bounded_prime h ha hab hg
  exact ⟨p,hp,(Nat.cast_le.mpr hl).trans hb,ht,hg'⟩

end SolvableDescentAndGrunwaldSystems
