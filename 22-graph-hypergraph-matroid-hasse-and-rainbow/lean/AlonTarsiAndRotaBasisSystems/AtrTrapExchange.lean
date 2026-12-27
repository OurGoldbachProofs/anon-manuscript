import Mathlib.LinearAlgebra.Determinant
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# A three-row local obstruction

The residual column has a three-element circuit. Its entry in each row is in the
span of the other two entries of either successful column. Even permuting one
entire row cannot repair the array. Two transpositions in different rows suffice.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Atr.Trap


variable {K : Type*} [Field K]

abbrev Idx := Fin 3
abbrev Vec (K : Type*) := Idx → K
abbrev Table (K : Type*) := Idx → Idx → Vec K

def IsBasis (v : Idx → Vec K) : Prop :=
  LinearIndependent K v ∧ Submodule.span K (Set.range v) = ⊤

theorem isBasis_iff (v : Idx → Vec K) : IsBasis v ↔ (Matrix.of v).det ≠ 0 := by
  rw [IsBasis, (Pi.basisFun K Idx).is_basis_iff_det, Pi.basisFun_det_apply,
    isUnit_iff_ne_zero]

def grid (t : K) : Table K :=
  ![![![0, 0, 1], ![t, -1, 1], ![1, 0, 0]],
    ![![1, 1, 1], ![t+1, 0, 1], ![0, 1, 0]],
    ![![0, 1, 1], ![t, 0, 1], ![1, 1, 0]]]

def col (D : Table K) (j : Idx) : Idx → Vec K := fun i => D i j

def changeRow (D : Table K) (r : Idx) (σ : Equiv.Perm Idx) : Table K :=
  fun i j => if i = r then D i (σ j) else D i j

theorem grid_rows (t : K) (i : Idx) : (Matrix.of (grid t i)).det = ![1, t, t+1] i := by
  fin_cases i <;> simp [Matrix.det_fin_three, grid]
  ring

theorem grid_cols (t : K) (j : Idx) : (Matrix.of (col (grid t) j)).det = ![1, 1, 0] j := by
  fin_cases j <;> simp [Matrix.det_fin_three, grid, col]

theorem start (t : K) (ht : t ≠ 0) (hu : t + 1 ≠ 0) :
    (∀ i, IsBasis (grid t i)) ∧ (∀ j, IsBasis (col (grid t) j) ↔ j ≠ 2) := by
  constructor
  · intro i
    rw [isBasis_iff, grid_rows]
    fin_cases i
    · exact one_ne_zero
    · exact ht
    · exact hu
  · intro j
    rw [isBasis_iff, grid_cols]
    fin_cases j <;> simp

/-- The third column is dependent, yet each proper pair extends by the last coordinate. -/
theorem residual (t : K) (i j : Idx) (h : i ≠ j) :
    IsBasis ![grid t i 2, grid t j 2, ![0, 0, 1]] := by
  rw [isBasis_iff]
  fin_cases i <;> fin_cases j <;> simp [grid, Matrix.det_fin_three] at h ⊢

theorem rejected (t : K) (r j : Idx) :
    (Matrix.of (fun i => if i = r then grid t i 2 else grid t i j)).det = 0 := by
  fin_cases r <;> fin_cases j <;> simp [Matrix.det_fin_three, grid]
  ring

/-- Any row permutation must place its residual vector somewhere. -/
theorem single_row_fails (t : K) (r : Idx) (σ : Equiv.Perm Idx) :
    ¬ ∀ j, IsBasis (col (changeRow (grid t) r σ) j) := by
  intro h
  have hn := (isBasis_iff _).mp (h (σ.symm 2))
  unfold col changeRow at hn
  rw [σ.apply_symm_apply] at hn
  exact hn (rejected t r _)

def between (t : K) : Table K := changeRow (grid t) 0 (Equiv.swap 1 2)
def repair (t : K) : Table K := changeRow (between t) 2 (Equiv.swap 0 1)

theorem intermediate (t : K) (j : Idx) :
    (Matrix.of (col (between t) j)).det = ![1, 0, -1] j := by
  fin_cases j <;> simp [Matrix.det_fin_three, col, between, changeRow, Equiv.swap_apply_def, grid]

theorem repaired (t : K) (j : Idx) :
    (Matrix.of (col (repair t) j)).det = ![-t, -1, -1] j := by
  fin_cases j <;>
    simp [Matrix.det_fin_three, col, repair, between, changeRow, Equiv.swap_apply_def, grid]

theorem changeRow_preserves (D : Table K) (h : ∀ i, IsBasis (D i)) (r : Idx)
    (σ : Equiv.Perm Idx) (i : Idx) : IsBasis (changeRow D r σ i) := by
  by_cases hi : i = r
  · have he : Matrix.of (changeRow D r σ i) = (Matrix.of (D i)).submatrix σ id := by
      ext
      simp [changeRow, hi]
    rw [isBasis_iff, he, Matrix.det_permute]
    refine mul_ne_zero ?_ ((isBasis_iff _).mp (h i))
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he | he <;> simp [he]
  · rw [show changeRow D r σ i = D i by funext j; simp [changeRow, hi]]
    exact h i

theorem two_swaps (t : K) (ht : t ≠ 0) (hu : t + 1 ≠ 0) :
    (∀ i, IsBasis (repair t i)) ∧ ∀ j, IsBasis (col (repair t) j) := by
  constructor
  · exact changeRow_preserves _ (changeRow_preserves _ (start t ht hu).1 _ _) _ _
  · intro j
    rw [isBasis_iff, repaired]
    fin_cases j <;> simp [ht]

/-- Restricting every move to a fixed pair of columns cannot help. Any sequence
of such moves is equivalent to exchanging a subset of the three rows. -/
theorem fixed_pair_fails (t : K) (j : Idx) (p : Idx → Bool) :
    ¬ (IsBasis (fun i => if p i then grid t i 2 else grid t i j) ∧
       IsBasis (fun i => if p i then grid t i j else grid t i 2)) := by
  have left (r : Idx) (h : ∀ i, p i = true ↔ i = r) :
      ¬ IsBasis (fun i => if p i then grid t i 2 else grid t i j) := by
    simp_rw [h, isBasis_iff]
    exact fun hn => hn (rejected t r j)
  have right (r : Idx) (h : ∀ i, p i = true ↔ i ≠ r) :
      ¬ IsBasis (fun i => if p i then grid t i j else grid t i 2) := by
    have he : (fun i => if p i then grid t i j else grid t i 2) =
        (fun i => if i = r then grid t i 2 else grid t i j) := by
      funext i
      by_cases hi : i = r <;> simp [h, hi]
    rw [he, isBasis_iff]
    exact fun hn => hn (rejected t r j)
  have last : ¬ IsBasis (fun i => grid t i 2) := by
    rw [isBasis_iff]
    exact fun hn => hn (grid_cols t 2)
  rintro ⟨hl, hr⟩
  by_cases hp : p 0 = true <;> by_cases hq : p 1 = true <;> by_cases hs : p 2 = true
  · have he : ∀ i, p i = true := by intro i; fin_cases i <;> assumption
    simp only [he, ↓reduceIte] at hl
    exact last hl
  · exact right 2 (by intro i; fin_cases i <;> simp_all) hr
  · exact right 1 (by intro i; fin_cases i <;> simp_all) hr
  · exact left 0 (by intro i; fin_cases i <;> simp_all) hl
  · exact right 0 (by intro i; fin_cases i <;> simp_all) hr
  · exact left 1 (by intro i; fin_cases i <;> simp_all) hl
  · exact left 2 (by intro i; fin_cases i <;> simp_all) hl
  · have he : ∀ i, ¬ p i = true := by intro i; fin_cases i <;> assumption
    simp only [he] at hr
    exact last hr

end Atr.Trap
