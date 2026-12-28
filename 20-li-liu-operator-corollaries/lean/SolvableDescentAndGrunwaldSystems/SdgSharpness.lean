import SolvableDescentAndGrunwaldSystems.SdgFrobenius
import SolvableDescentAndGrunwaldSystems.SdgDeterminant

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

variable {K : Type} [Field K] [Fintype K]

theorem boundary_affine_failure (K : Type) [Field K] [Fintype K] :
    ∃ p : MvPolynomial Unit K, p.degreeOf () = Fintype.card K ∧
      (∃ u : Unit → LaurentSeries K, MvPolynomial.aeval u p ≠ 0) ∧
      ∀ (x : Unit → K) (y : K), MvPolynomial.eval x p * y + 1 ≠ 0 := by
  exact ⟨frobGap K,gap_degree K,⟨_,series_gap K⟩,fun x y => by simp [gap_vanishes]⟩

theorem exact_threshold (K : Type) [Field K] [Fintype K] (d : ℕ) :
    (∀ p : MvPolynomial Unit K, p.degreeOf () ≤ d →
      (∃ u : Unit → LaurentSeries K, MvPolynomial.aeval u p ≠ 0) →
      ∃ x : Unit → K, MvPolynomial.eval x p ≠ 0) ↔ d < Fintype.card K := by
  constructor
  · intro h
    by_contra! he
    obtain ⟨x,hx⟩ := h (frobGap K) ((gap_degree K).trans_le he) ⟨_,series_gap K⟩
    exact hx (gap_vanishes x)
  · rintro h p hp ⟨u,hu⟩
    exact series_descent p (fun i => by cases i; exact lt_of_le_of_lt hp h) u hu

end SolvableDescentAndGrunwaldSystems
