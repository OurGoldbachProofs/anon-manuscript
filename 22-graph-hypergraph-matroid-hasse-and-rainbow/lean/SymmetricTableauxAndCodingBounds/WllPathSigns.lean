module

public import SymmetricTableauxAndCodingBounds.SymDAG

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

noncomputable section

namespace SymmetricTableauxAndCodingBounds.Paths

open Finset

/-- Unsigned sum over both matchings of two sources to two sinks. -/
def unsignedTwo (M : Matrix (Fin 2) (Fin 2) ℤ) :=
  M 0 0 * M 1 1 + M 0 1 * M 1 0

theorem unsigned_failure :
    let M := pathMatrix (fun _ _ : Fin 2 => (1 : ℤ)) id ![1,0]
    M.det = -1 ∧ unsignedTwo M = 1 ∧ M.det ≠ unsignedTwo M := by
  intro M
  have h : M.det = -1 := reversed_terminals
  have a : M 0 1 = 1 := diagonal_paths _ (0 : Fin 2)
  have b : M 1 0 = 1 := diagonal_paths _ (1 : Fin 2)
  have e : unsignedTwo M = 1 := by
    rw [Matrix.det_fin_two,a,b] at h
    unfold unsignedTwo
    rw [a,b]
    linarith
  exact ⟨h,e,by rw [h,e]; decide⟩

/-- An intersection at the common terminal pairs the two singleton systems. -/
theorem cancellation_example :
    let M := pathMatrix (fun _ _ : Fin 1 => (1 : ℤ))
      (fun _ : Fin 2 => 0) (fun _ => 0)
    M.det = 0 ∧ unsignedTwo M = 2 := by
  simp [Matrix.det_fin_two, unsignedTwo, pathMatrix, diagonal_paths]

theorem no_paths_system (V : Type*) [LinearOrder V] [Fintype V] (R : Type*) [CommRing R]
    (W : V → V → R) (A B : Fin 0 → V) : (pathMatrix W A B).det = 1 :=
  Matrix.det_isEmpty

end SymmetricTableauxAndCodingBounds.Paths
