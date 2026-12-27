import LogRankSignedRectangleAndTensorSystems.LrsSSperner
import LogRankSignedRectangleAndTensorSystems.LrsFoolingPower
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

def cycleBit (i j : Fin 4) : Bool := decide (j = i ∨ j = i + 1)

noncomputable def squareCycle : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => if cycleBit i j then 1 else 0

theorem cycle_binary : Binary squareCycle := by
  intro x y
  cases h : cycleBit x y <;> simp [squareCycle, h]

theorem cycle_fooling : Fooling squareCycle id id := by
  have h : ∀ i j : Fin 4, i ≠ j → cycleBit i j = false ∨ cycleBit j i = false := by
    decide
  constructor
  · intro i
    simp [squareCycle, cycleBit]
  · intro i j hne
    rcases h i j hne with hz|hz
    · left
      simp [squareCycle, hz]
    · right
      simp [squareCycle, hz]

theorem cycle_antichain : ∀ i j, i ≠ j → ∃ y, squareCycle j y < squareCycle i y := by
  have h : ∀ i j : Fin 4, i ≠ j → ∃ y, cycleBit j y = false ∧ cycleBit i y = true := by
    decide
  intro i j hne
  obtain ⟨y,hj,hi⟩ := h i j hne
  exact ⟨y,by simp [squareCycle, hi, hj]⟩

theorem cycle_rank : squareCycle.rank = 3 := by
  let A : Matrix (Fin 4) (Fin 3) ℝ := squareCycle.submatrix id Fin.castSucc
  let B : Matrix (Fin 3) (Fin 4) ℝ :=
    Matrix.of fun i j => if j = 3 then (if i = 1 then -1 else 1)
      else if j = i.castSucc then 1 else 0
  have e : squareCycle = A * B := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_succ, squareCycle, cycleBit]
  have hdet : (A.submatrix Fin.castSucc id).det ≠ 0 := by
    norm_num [A, Matrix.det_fin_three, squareCycle, cycleBit]
  apply le_antisymm
  · rw [e]
    exact (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_width A)
  · have hl := (Matrix.rank_of_det_ne_zero hdet).symm.le.trans
      (Matrix.rank_submatrix_le A Fin.castSucc id)
    simpa using hl.trans (Matrix.rank_submatrix_le squareCycle id Fin.castSucc)

theorem cycle_signed_partition : srr squareCycle = 4 ∧ nrr squareCycle = 4 := by
  have lb := signed_row_antichain cycle_binary (by simp) cycle_antichain
  have ub : nrr squareCycle ≤ 4 := by simpa using nrr_le (sumTiles_rows cycle_binary)
  have hm := srr_le_nrr cycle_binary
  exact ⟨le_antisymm (hm.trans ub) lb, le_antisymm ub (lb.trans hm)⟩

theorem cycle_partition_power (k : ℕ) : nrr (tensorPower squareCycle k) = 4 ^ k := by
  simpa using tight_diagonal cycle_binary cycle_fooling k

theorem cycle_rank_power (k : ℕ) : (tensorPower squareCycle k).rank = 3 ^ k := by
  rw [rank_tensorPower, cycle_rank]

theorem cycle_power_gap :
    srr (tensorPower squareCycle 17) < nrr (tensorPower squareCycle 17) := by
  apply lt_of_le_of_lt (hls_signed_bound (binary_power cycle_binary 17))
  rw [cycle_partition_power, cycle_rank_power, hlsCost]
  have hc : Nat.clog 2 (3 ^ 17) ≤ 27 := Nat.clog_le_of_le_pow (by decide)
  exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (Nat.add_le_add_right
    (Nat.mul_le_mul_left 2 hc) _))) (by decide)

theorem cycle_signed_not_multiplicative :
    srr (tensorPower squareCycle 17) < srr squareCycle ^ 17 := by
  simpa only [cycle_partition_power,cycle_signed_partition.1] using cycle_power_gap

theorem cycle_arithmetic (c n : ℕ) (hn : n = 13 * c + 1) :
    c * (4 * (6*n * 2 + 1) * 3 ^ (6*n)) < 4 ^ (6*n) := by
  have h : c * (4 * (6*n * 2 + 1)) < (2 * n) ^ 2 := by
    subst n
    nlinarith only [Nat.zero_le (c ^ 2)]
  have he : c * (4 * (6*n * 2 + 1)) < (2 ^ n) ^ 2 :=
    lt_of_lt_of_le h (Nat.pow_le_pow_left (twice_le_two_pow n) _)
  calc
    _ = c * (4 * (6*n * 2 + 1)) * 3 ^ (6*n) := by rw [mul_assoc c]
    _ < (2 ^ n) ^ 2 * 3 ^ (6*n) := Nat.mul_lt_mul_of_pos_right he (by positivity)
    _ = (2 ^ 2 * 3 ^ 6) ^ n := by rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm n]
    _ ≤ (4 ^ 6) ^ n := Nat.pow_le_pow_left (by decide) _
    _ = _ := (pow_mul _ _ _).symm

-- This family rules out even a constant-factor conversion from signed
-- to positive tiles. It does not rule out polynomial conversion.
theorem cycle_arbitrary_gap (c : ℕ) :
    ∃ k : ℕ, c * srr (tensorPower squareCycle k) < nrr (tensorPower squareCycle k) ∧
      c * (tensorPower squareCycle k).rank < nrr (tensorPower squareCycle k) := by
  let k := 6 * (13*c+1)
  have hs : c * srr (tensorPower squareCycle k) < nrr (tensorPower squareCycle k) := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_left c (hls_power cycle_binary k))
    rw [cycle_partition_power, cycle_rank, show Nat.clog 2 3 = 2 by decide]
    exact cycle_arithmetic c _ rfl
  exact ⟨k,hs,lt_of_le_of_lt (Nat.mul_le_mul_left c (rank_le_srr (binary_power cycle_binary k))) hs⟩

end LogRankSignedRectangleAndTensorSystems
