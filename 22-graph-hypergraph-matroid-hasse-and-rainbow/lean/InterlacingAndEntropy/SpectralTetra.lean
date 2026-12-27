module

public import InterlacingAndEntropy.SpectralLift

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace InterlacingAndEntropy.Spectral
open Matrix Module Finset WithLp

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
variable {A : Matrix V V ℝ}

open InterlacingAndEntropy.Matching
open Polynomial

omit [Fintype V] [DecidableEq V] in
theorem all_negative (G : SimpleGraph V) [DecidableRel G.Adj] :
    signed (R := ℝ) G (fun _ => true) = -G.adjMatrix ℝ := by
  ext i j
  by_cases h : G.Adj i j <;> simp [signed, SimpleGraph.adjMatrix_apply, h]

omit [Fintype V] [DecidableEq V] in
theorem all_positive (G : SimpleGraph V) [DecidableRel G.Adj] :
    signed (R := ℝ) G (fun _ => false) = G.adjMatrix ℝ := by
  ext i j
  by_cases h : G.Adj i j <;> simp [signed, SimpleGraph.adjMatrix_apply, h]

abbrev tetra : SimpleGraph (Fin 4) := ⊤

theorem tetra_degree : tetra.IsRegularOfDegree 3 := by
  simpa using (SimpleGraph.IsRegularOfDegree.top (V := Fin 4))

theorem tetra_old :
    (tetra.adjMatrix ℝ).charpoly = (X-3) * (X+1)^3 := by
  have he : tetra.adjMatrix ℝ =
      vecMulVec (1 : Fin 4 → ℝ) 1 - Matrix.scalar (Fin 4) 1 := by
    ext i j
    by_cases h : i = j <;> simp [tetra, h]
  rw [he, charpoly_sub_scalar, charpoly_vecMulVec, sub_comp, smul_comp, pow_comp,
    pow_comp, X_comp, Polynomial.smul_eq_C_mul]
  norm_num [dotProduct]
  rw [show C (4 : ℝ) = 4 by exact map_ofNat C 4]
  ring

abbrev negativeTetra := signed (R := ℝ) tetra (fun _ => true)

theorem tetra_new : negativeTetra.charpoly = (X+3) * (X-1)^3 := by
  have he : negativeTetra =
      vecMulVec (-1 : Fin 4 → ℝ) 1 - Matrix.scalar (Fin 4) (-1) := by
    unfold negativeTetra
    rw [all_negative]
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [he, charpoly_sub_scalar, charpoly_vecMulVec, sub_comp, smul_comp, pow_comp,
    pow_comp, X_comp, Polynomial.smul_eq_C_mul]
  norm_num [dotProduct]
  rw [show C (4 : ℝ) = 4 by exact map_ofNat C 4]
  ring

theorem tetra_cover : ((twoLift tetra (fun _ => true)).adjMatrix ℝ).charpoly =
    (X-3) * (X+1)^3 * ((X+3) * (X-1)^3) := by
  rw [lift_charpoly, tetra_old]
  exact congrArg (_ * ·) tetra_new

theorem tetra_new_iff (x : ℝ) : x ∈ spectrum ℝ negativeTetra ↔ x = -3 ∨ x = 1 := by
  rw [mem_spectrum_iff_isRoot_charpoly, tetra_new, IsRoot.def]
  norm_num [mul_eq_zero, sub_eq_zero, eq_neg_iff_add_eq_zero]

theorem tetra_not_bipartite : ¬tetra.IsBipartite := by
  intro hg
  have hs := bipartite_new_spectrum tetra (fun _ => true) hg 3
  rw [tetra_new_iff, tetra_new_iff] at hs
  norm_num at hs

/-- A successful upper bound need not bound absolute values. -/
theorem tetra_separation :
    IsGreatest (spectrum ℝ negativeTetra) 1 ∧ IsLeast (spectrum ℝ negativeTetra) (-3) ∧
    1 ≤ 2 * Real.sqrt 2 ∧ 2 * Real.sqrt 2 < 3 := by
  have h1 : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have h2 : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  refine ⟨⟨(tetra_new_iff _).mpr (Or.inr rfl), ?_⟩, ⟨(tetra_new_iff _).mpr (Or.inl rfl),
    ?_⟩, by linarith, by linarith⟩
  all_goals
    intro x hx
    rcases (tetra_new_iff _).mp hx with rfl | rfl <;> norm_num

end InterlacingAndEntropy.Spectral
