import GraphMatroidUltimateCore.ExtRows
import Mathlib.LinearAlgebra.Determinant

/-!
The top coefficient, for row coordinates followed by column coordinates. Forgetting whole
switches instead uses the interleaved order. Both conventions are computed below.
-/

noncomputable section

namespace GraphMatroidUltimate

open ExteriorAlgebra

variable (R : Type*) [CommRing R] {n : ℕ}

/-- The two copies of the coordinate module. -/
abbrev ExtSpace (R : Type*) (n : ℕ) := (Fin n → R) × (Fin n → R)

def extRow (i : Fin n) : ExtSpace R n := (Pi.basisFun R _ i, 0)

def extCo (j : Fin n) : ExtSpace R n := (0, Pi.basisFun R _ j)

def extRowDual (i : Fin n) : Module.Dual R (ExtSpace R n) :=
  (LinearMap.proj i).comp (LinearMap.fst R _ _)

def extCoDual (j : Fin n) : Module.Dual R (ExtSpace R n) :=
  (LinearMap.proj j).comp (LinearMap.snd R _ _)

theorem extRowDual_same (i : Fin n) : extRowDual R i (extRow R i) = 1 := by
  simp [extRowDual, extRow]

theorem extRowDual_ne (i j : Fin n) (h : i ≠ j) : extRowDual R i (extRow R j) = 0 := by
  simp [extRowDual, extRow, h]

theorem extCoDual_same (i : Fin n) : extCoDual R i (extCo R i) = 1 := by
  simp [extCoDual, extCo]

theorem extCoDual_ne (i j : Fin n) (h : i ≠ j) : extCoDual R i (extCo R j) = 0 := by
  simp [extCoDual, extCo, h]

variable {R}

/-- All pairs of indices, in row-major order. -/
def extIndices (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i => (List.finRange n).map (Prod.mk i)

/-- The ordered product of the matrix factors indexed by a list of pairs. -/
def extEntries (M : Matrix (Fin n) (Fin n) R) (l : List (Fin n × Fin n)) :
    ExteriorAlgebra R (ExtSpace R n) :=
  (l.map fun e => 1 + M e.1 e.2 • (ι R (extRow R e.1) * ι R (extCo R e.2))).prod

theorem extEntries_factors (M : Matrix (Fin n) (Fin n) R) (l : List (Fin n × Fin n)) :
    extEntries M l =
      (l.map fun e => extFactor R (extRow R e.1) (M e.1 e.2 • extCo R e.2)).prod := by
  simp only [extEntries, extFactor_smul]

theorem extEntries_perm (M : Matrix (Fin n) (Fin n) R)
    {l k : List (Fin n × Fin n)} (h : l.Perm k) : extEntries M l = extEntries M k := by
  rw [extEntries_factors, extEntries_factors]
  refine (h.map _).prod_eq' ?_
  rw [List.pairwise_map, List.pairwise_iff_getElem]
  exact fun _ _ _ _ _ => extFactor_central _ _ _

theorem extEntries_append (M : Matrix (Fin n) (Fin n) R) (l k : List (Fin n × Fin n)) :
    extEntries M (l ++ k) = extEntries M l * extEntries M k := by
  rw [extEntries, List.map_append, List.prod_append, extEntries, extEntries]

theorem extEntries_row (M : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    extEntries M ((List.finRange n).map (Prod.mk i)) =
      extFactor R (extRow R i) (0, M i) := by
  rw [extEntries_factors, List.map_map]
  change ((List.finRange n).map (fun j => extFactor R (extRow R i) (M i j • extCo R j))).prod = _
  rw [extFactor_row _ (fun j => M i j • extCo R j), ← List.ofFn_eq_map, List.sum_ofFn]
  have h := (Pi.basisFun R (Fin n)).sum_repr (M i)
  simp only [Pi.basisFun_repr] at h
  have hs := congrArg (LinearMap.inr R (Fin n → R) (Fin n → R)) h
  rw [map_sum] at hs
  simp only [map_smul] at hs
  exact congrArg (extFactor R (extRow R i)) hs

theorem extEntries_all (M : Matrix (Fin n) (Fin n) R) :
    extEntries M (extIndices n) =
      ((List.finRange n).map fun i => extFactor R (extRow R i) (0, M i)).prod := by
  suffices ∀ l : List (Fin n),
      extEntries M (l.flatMap fun i => (List.finRange n).map (Prod.mk i)) =
        (l.map fun i => extFactor R (extRow R i) (0, M i)).prod from this (List.finRange n)
  intro k
  induction k with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons, extEntries_append, extEntries_row, ih, List.map_cons, List.prod_cons]

/-- Extract all column coordinates and take the scalar part. -/
def extCoVolume (R : Type*) [CommRing R] (n : ℕ) :
    ExteriorAlgebra R (ExtSpace R n) →ₗ[R] R :=
  algebraMapInv.toLinearMap.comp (extSweep (extCoDual R) (List.finRange n))

theorem extCoVolume_standard (R : Type*) [CommRing R] (n : ℕ) :
    extCoVolume R n (ιMulti R n (extCo R)) = 1 := by
  rw [extCoVolume, LinearMap.comp_apply, ιMulti_apply, List.ofFn_eq_map,
    extSweep_standard _ _ (extCoDual_same R) (extCoDual_ne R) _ (List.nodup_finRange n),
    AlgHom.toLinearMap_apply, map_one]

theorem extCoVolume_det (M : Matrix (Fin n) (Fin n) R) :
    extCoVolume R n (ιMulti R n fun i => (0, M i)) = M.det := by
  let f := (extCoVolume R n).compAlternatingMap
    ((ιMulti R n).compLinearMap (LinearMap.inr R (Fin n → R) (Fin n → R)))
  have h : f (Pi.basisFun R (Fin n)) = 1 := extCoVolume_standard R n
  change f M = _
  rw [f.eq_smul_basis_det (Pi.basisFun R (Fin n)), h, one_smul]
  exact Pi.basisFun_det_apply (fun i j => M i j)

/-- Coefficient in row-then-column order. -/
def extGrouped (R : Type*) [CommRing R] (n : ℕ) :
    ExteriorAlgebra R (ExtSpace R n) →ₗ[R] R :=
  (extCoVolume R n).comp (extSweep (extRowDual R) (List.finRange n))

theorem exteriorDeterminant (M : Matrix (Fin n) (Fin n) R) :
    extGrouped R n (extEntries M (extIndices n)) = (-1 : R) ^ n.choose 2 * M.det := by
  rw [extGrouped, LinearMap.comp_apply, extEntries_all,
    extSweep_rows (extRowDual R) (extRow R) (fun i => (0, M i))
      (extRowDual_same R) (extRowDual_ne R) (fun _ _ => rfl) _ (List.nodup_finRange n),
    List.length_finRange, map_smul, smul_eq_mul, ← List.ofFn_eq_map]
  exact congrArg ((-1 : R) ^ n.choose 2 * ·) (extCoVolume_det M)

/-- The same product, contracted one switch at a time, in any switch order. -/
theorem exteriorPairedDeterminant (M : Matrix (Fin n) (Fin n) R)
    (l : List (Fin n)) (h : l.Perm (List.finRange n)) :
    algebraMapInv (extPaired (extRowDual R) (extCoDual R) l (extEntries M (extIndices n))) =
      M.det := by
  rw [extPaired_perm _ _ h, extPaired_group, List.length_finRange, map_smul, smul_eq_mul]
  change (-1 : R) ^ n.choose 2 * extGrouped R n (extEntries M (extIndices n)) = _
  rw [exteriorDeterminant, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]

end GraphMatroidUltimate
