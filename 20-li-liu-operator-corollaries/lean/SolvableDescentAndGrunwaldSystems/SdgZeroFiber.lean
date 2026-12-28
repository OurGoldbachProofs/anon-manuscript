import SolvableDescentAndGrunwaldSystems.SdgDeterminant
import SolvableDescentAndGrunwaldSystems.SdgCramer

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

variable {K I J : Type} [Field K] [Fintype K] [Finite I] [Fintype J] [DecidableEq J]

theorem uniform_affine_fiber (M : Matrix J J (MvPolynomial I K)) (d : I → J → ℕ)
    (h : columnBudget M d) (u : I → LaurentSeries K)
    (hu : ((MvPolynomial.aeval u).toRingHom.mapMatrix M).det ≠ 0) :
    ∃ x : I → K, ∀ b : J → K, ∃! y, ((MvPolynomial.eval x).mapMatrix M).mulVec y + b = 0 := by
  obtain ⟨x,hx⟩ := matrix_descent M d h u hu
  let N := (MvPolynomial.eval x).mapMatrix M
  exact ⟨x,fun b => ⟨_,correction_zero N hx b,fun _ hy =>
    (affine_bijective N hx b).1 (hy.trans (correction_zero N hx b).symm)⟩⟩

theorem affine_target (M : Matrix J J (MvPolynomial I K)) (d : I → J → ℕ)
    (h : columnBudget M d) (u : I → LaurentSeries K)
    (hu : ((MvPolynomial.aeval u).toRingHom.mapMatrix M).det ≠ 0)
    (b : (I → K) → J → K) (t : J → K) :
    ∃ x y, ((MvPolynomial.eval x).mapMatrix M).mulVec y + b x = t := by
  obtain ⟨x,hx⟩ := matrix_descent M d h u hu
  obtain ⟨y,hy⟩ := (affine_bijective _ hx (b x)).2 t
  exact ⟨x,y,hy⟩

end SolvableDescentAndGrunwaldSystems
