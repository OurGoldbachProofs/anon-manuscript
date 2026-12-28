import SolvableDescentAndGrunwaldSystems.SdgZeroFiber

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

/-! An invertible submatrix suffices. Set every unused variable to zero. -/
variable {K I J L : Type} [Field K] [Fintype K] [Finite I] [Fintype J] [DecidableEq J]

theorem chosen_minor (M : Matrix J L (MvPolynomial I K)) (e : J ↪ L)
    (d : I → J → ℕ) (h : columnBudget (M.submatrix id e) d) (u : I → LaurentSeries K)
    (hu : ((MvPolynomial.aeval u).toRingHom.mapMatrix (M.submatrix id e)).det ≠ 0)
    (b : (I → K) → J → K) :
    ∃ (x : I → K) (y : J → K), ∀ a, (∑ j, MvPolynomial.eval x (M a (e j)) * y j) + b x a = 0 := by
  obtain ⟨x,hx⟩ := uniform_affine_fiber _ d h u hu
  obtain ⟨y,hy,_⟩ := hx (b x)
  exact ⟨x,y,fun a => congrFun hy a⟩

end SolvableDescentAndGrunwaldSystems
