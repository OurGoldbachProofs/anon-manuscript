module

public import StructuralGraphsAndMatroidFlow.SpecSimpleTree

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

open Matrix SimpleGraph
namespace StructuralGraphsAndMatroidFlow
namespace Spectral

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- On deleting one vertex the complete Laplacian is a rank-one
perturbation of the scalar matrix. -/
theorem completeCofactor (r : V) (hn : 2 ≤ Fintype.card V) :
    cofactor ((⊤ : SimpleGraph V).lapMatrix ℤ) r =
      (Fintype.card V : ℤ) ^ (Fintype.card V - 2) := by
  let n := Fintype.card V
  have hp : 2 ≤ n := hn
  have hqn : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  let W := {v : V // v ≠ r}
  let L := ((⊤ : SimpleGraph V).lapMatrix ℤ).submatrix
    (Subtype.val : W → V) (Subtype.val : W → V)
  let u : W → ℚ := fun _ => -(n : ℚ)⁻¹
  let v : W → ℚ := fun _ => 1
  have hL : L.map (fun x => (x : ℚ)) =
      (n : ℚ) • (1 + Matrix.replicateCol Unit u * Matrix.replicateRow Unit v) := by
    ext i j
    have hd : (⊤ : SimpleGraph V).degree i = n - 1 := IsRegularOfDegree.top _
    by_cases he : i = j
    · subst j
      simp only [L, map_apply, Matrix.submatrix_apply, lapMatrix, Matrix.sub_apply, degMatrix,
        diagonal_apply_eq, hd, adjMatrix_apply, top_adj, ne_eq, not_true_eq_false, ↓reduceIte, sub_zero, Int.cast_sub, Int.cast_one, Int.cast_natCast,
        Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, Matrix.smul_apply, smul_eq_mul,
        Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, Matrix.replicateCol_apply,
        Matrix.replicateRow_apply, Fintype.sum_unique, u, v]
      field_simp
      ring
    · have hij : i.val ≠ j.val := fun e => he (Subtype.ext e)
      simp only [L, map_apply, Matrix.submatrix_apply, lapMatrix, Matrix.sub_apply, degMatrix,
        diagonal_apply_ne _ hij, adjMatrix_apply, top_adj, ite_eq_left hij, zero_sub,
        Int.cast_neg, Int.cast_one, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
        Matrix.one_apply_ne he, Matrix.mul_apply, Matrix.replicateCol_apply,
        Matrix.replicateRow_apply, Fintype.sum_unique, u, v]
      field_simp
      ring
  have hc : Fintype.card {v // v ≠ r} = n - 1 := puncturedCard r
  have hdet : (L.det : ℚ) = (n : ℚ) ^ (n - 2) := by
    rw [Int.cast_det, hL, Matrix.det_smul, Matrix.det_one_add_replicateCol_mul_replicateRow]
    simp only [dotProduct, u, v, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      hc, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
    field_simp
    ring
  change L.det = (n : ℤ) ^ (n - 2)
  exact_mod_cast hdet

theorem cayley [Nonempty V] :
    (spanningTrees (⊤ : SimpleGraph V)).card =
      Fintype.card V ^ (Fintype.card V - 2) := by
  let r : V := Classical.ofNonempty
  have hp : 0 < Fintype.card V := Fintype.card_pos
  have he : cofactor ((⊤ : SimpleGraph V).lapMatrix ℤ) r =
      (Fintype.card V : ℤ) ^ (Fintype.card V - 2) := by
    by_cases h : 2 ≤ Fintype.card V
    · exact completeCofactor r h
    · unfold cofactor
      rw [Matrix.det_eq_one_of_card_eq_zero (by rw [puncturedCard]; omega),
        show Fintype.card V - 2 = 0 by omega, pow_zero]
  rw [kirchhoffSimple] at he
  exact_mod_cast he

theorem cayleyOne : (spanningTrees (⊤ : SimpleGraph (Fin 1))).card = 1 := by
  rw [cayley]
  decide

end Spectral
end StructuralGraphsAndMatroidFlow
