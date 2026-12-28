import SolvableDescentAndGrunwaldSystems.SdgSpecialization
import Mathlib.RingTheory.LaurentSeries

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

variable {K I : Type} [Field K] [Fintype K] [Finite I]

theorem series_descent (p : MvPolynomial I K) (h : inBudget p)
    (u : I → LaurentSeries K) (hu : MvPolynomial.aeval u p ≠ 0) :
    ∃ x : I → K, MvPolynomial.eval x p ≠ 0 :=
  nonzero_point p h (fun e => hu (by rw [e, map_zero]))

theorem coefficient_descent (p : MvPolynomial I K) (h : inBudget p)
    (u : I → LaurentSeries K) (d : ℤ)
    (hd : (MvPolynomial.aeval u p).coeff d ≠ 0) :
    ∃ x : I → K, MvPolynomial.eval x p ≠ 0 :=
  series_descent p h u (fun he => hd (by rw [he, HahnSeries.coeff_zero]))

end SolvableDescentAndGrunwaldSystems
