import MalleConjectureAndStackyTamagawaSystems.MstTauberianResidue

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

/-- The spectral mass is paired with the cardinal of the character group. -/
theorem stackTransfer {P B : Type*} [Fintype B] (pairing : B → P → AddCircle (1 : ℚ))
    (mass : Set P → ℝ) (W : Set P) (spectral : ℝ)
    (weight : BrauerManinWeighting pairing mass W spectral)
    {a : ℝ} {b dual : ℕ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < dual)
    (hs : 0 < spectral) {u : ℕ → ℝ} {R : ℂ → ℂ}
    (h0 : u 0 = 0) (hu : ∀ n, 0 ≤ u n) (T : TauberianEulerTransfer)
    (hR : regularizedSeries u a b R)
    (hr : R a = ((a^b * (spectral / dual) : ℝ) : ℂ)) :
    MalleAsymptotic (summatoryCount u) a b
      (a^(b-1) * (Fintype.card B * mass {x | x ∈ W ∧ ∀ β, pairing β x = 0} / dual) /
        (Nat.factorial (b-1) : ℝ)) := by
  unfold BrauerManinWeighting at weight
  rw [← weight]
  exact transferTamagawa T h0 hu ha hb _ (div_pos hs (by exact_mod_cast hd)) hR hr

end MalleConjectureAndStackyTamagawaSystems
