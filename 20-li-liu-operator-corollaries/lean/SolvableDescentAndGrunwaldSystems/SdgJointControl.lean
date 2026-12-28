import SolvableDescentAndGrunwaldSystems.SdgZeroFiber
import SolvableDescentAndGrunwaldSystems.SdgRealization

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

/-! The rows of the control matrix run through all interior cells. -/
variable {K I : Type} [Field K] [Fintype K] [Finite I] {m n r : ℕ}

def tableVector (g : Fin m → Fin n → Fin r → K) (a : Fin m × Fin n × Fin r) :=
  g a.1 a.2.1 a.2.2

omit [Field K] [Fintype K] in
theorem table_injective :
    Function.Injective (tableVector (K := K) (m := m) (n := n) (r := r)) := by
  intro f g h
  exact funext fun i => funext fun j => funext fun k => congrFun h (i,j,k)

theorem full_control {J : Type} [Fintype J] [DecidableEq J]
    (M : Matrix J J (MvPolynomial I K)) (d : I → J → ℕ)
    (h : columnBudget M d) (u : I → LaurentSeries K)
    (hu : ((MvPolynomial.aeval u).toRingHom.mapMatrix M).det ≠ 0)
    (F : (I → K) → (J → K) → J → K)
    (model : ∀ x y, F x y - F x 0 = ((MvPolynomial.eval x).mapMatrix M).mulVec y) :
    ∃ x, Function.Surjective (F x) := by
  obtain ⟨x,hx⟩ := matrix_descent _ d h u hu
  refine ⟨x,fun t => ?_⟩
  obtain ⟨y,hy⟩ := (affine_bijective _ hx (F x 0)).2 t
  exact ⟨y,(sub_eq_iff_eq_add.mp (model x y)).trans hy⟩

end SolvableDescentAndGrunwaldSystems
