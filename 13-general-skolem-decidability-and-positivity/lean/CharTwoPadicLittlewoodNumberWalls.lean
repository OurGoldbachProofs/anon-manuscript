module

public import CharTwoPadicLittlewoodNumberWalls.PlwAssembly

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Plw

/-- The diophantine criterion directly in the original variable. -/
theorem exact_t_criterion {K : Type*} [Field K] (S : ℤ → K) {c : ℝ} (hc : 1 < c) :
    0 < littlewoodInfimum c Polynomial.X (series (tailAt S 0)) ↔
      ∃ w : ℕ, ∀ s d : ℕ, ¬ Square S s d (w+1) := by
  have h := infimum_iff_wall Polynomial.X (by simp) S hc
  rwa [formal_substitution] at h

end Plw
