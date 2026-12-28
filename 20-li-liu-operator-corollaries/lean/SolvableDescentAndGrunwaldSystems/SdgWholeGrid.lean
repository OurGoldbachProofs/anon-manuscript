import SolvableDescentAndGrunwaldSystems.SdgJointControl

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

variable {K I : Type} [Field K] [Fintype K] [Finite I] {m n r : ℕ}

theorem smith_control
    (M : Matrix (Fin m × Fin n × Fin r) (Fin m × Fin n × Fin r) (MvPolynomial I K))
    (d : I → Fin m × Fin n × Fin r → ℕ)
    (h : columnBudget M d) (u : I → LaurentSeries K)
    (hu : ((MvPolynomial.aeval u).toRingHom.mapMatrix M).det ≠ 0)
    (F : (I → K) → (Fin m × Fin n × Fin r → K) →
      Fin (m+1) → Fin (n+1) → Fin (r+1) → K)
    (model : ∀ x y, tableVector (adjacent (F x y)) - tableVector (adjacent (F x 0)) =
      ((MvPolynomial.eval x).mapMatrix M).mulVec y)
    (hc : (((Fintype.card K - 1) ^ (r+1)) ^ (n+1)) ^ (m+1) <
      ((Fintype.card K ^ r) ^ n) ^ m) :
    ∃ x y, ∀ t, ∃ i j k, F x y i j k = t := by
  obtain ⟨x,hx⟩ := full_control M d h u hu
    (fun a b => tableVector (adjacent (F a b))) model
  obtain ⟨g,hg⟩ := smith_rectangular hc
  obtain ⟨y,hy⟩ := hx (tableVector g)
  exact ⟨x,y,hg _ (table_injective hy)⟩

end SolvableDescentAndGrunwaldSystems
