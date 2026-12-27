import LogRankSignedRectangleAndTensorSystems.LrsPartition
import LogRankSignedRectangleAndTensorSystems.LrsFoolingPower
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.Notation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

-- Each mask uses the least significant bit for the first coordinate.
def sixMask (i : Fin 6) : ℕ := ![21,11,38,25,52,42] i

noncomputable def six : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j => if (sixMask i).testBit j.val then 1 else 0

theorem six_binary : Binary six := by
  intro i j
  simp only [six, Matrix.of_apply]
  split <;> simp

theorem six_fooling : Fooling six id id := by
  have hd : ∀ i : Fin 6, (sixMask i).testBit i.val = true := by decide
  have hf : ∀ i j : Fin 6, i ≠ j →
      (sixMask i).testBit j.val = false ∨ (sixMask j).testBit i.val = false := by decide
  refine ⟨fun i => by simp [six,hd], ?_⟩
  intro i j h
  rcases hf i j h with he|he <;> simp [six,he]

def sixRow (i : Fin 4) : Set (Fin 6) := {x | Nat.testBit (![7,11,21,38] i) x.val}
def sixCol (i : Fin 4) : Set (Fin 6) := {y | Nat.testBit (![56,25,52,42] i) y.val}

theorem six_signed : HasSignedTiles six 4 := by
  refine ⟨sixRow,sixCol,fun i => if i = 0 then -1 else 1,fun i => by by_cases hi : i = 0 <;> simp [hi],?_⟩
  ext x y
  have hn : ∀ i j : Fin 6,
      (if (sixMask i).testBit j.val then (1 : ℤ) else 0) =
      ∑ k : Fin 4, (if k = 0 then (-1 : ℤ) else 1) *
        ((if Nat.testBit (![7,11,21,38] k) i.val then (1 : ℤ) else 0) *
         (if Nat.testBit (![56,25,52,42] k) j.val then (1 : ℤ) else 0)) := by
    decide +kernel
  have he := congrArg (fun a : ℤ => (a : ℝ)) (hn x y)
  simp only [Int.cast_sum, Int.cast_mul, apply_ite (fun z : ℤ => (z : ℝ)), Int.cast_one,
    Int.cast_zero, Int.cast_neg] at he
  simp only [six, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    tile_apply, bit, Set.indicator, sixRow, sixCol, Set.mem_ofPred_eq]
  exact he

def cornerIndex (i : Fin 4) : Fin 6 := i.castLE (by decide)

theorem six_rank_lower : 4 ≤ six.rank := by
  let A := six.submatrix cornerIndex cornerIndex
  let U : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1,1,-1,-1; 0,1,0,-1; 0,-1,1,1; -1,-1,1,2]
  have ha : A = !![1,0,1,0; 1,1,0,1; 0,1,1,0; 1,0,0,1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, six, cornerIndex, sixMask, Nat.testBit]
  have he : U * A = 1 := by
    rw [ha]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [U,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply]
  have h := Matrix.rank_mul_le_right U A
  rw [he,Matrix.rank_one,Fintype.card_fin] at h
  exact h.trans (Matrix.rank_submatrix_le six _ _)


theorem six_power (k : ℕ) :
    (tensorPower six k).rank = 4^k ∧ srr (tensorPower six k) = 4^k ∧
    nrr (tensorPower six k) = 6^k := by
  have hr := le_antisymm (rank_le_signedTiles six_signed) six_rank_lower
  obtain ⟨hu,hv,_⟩ := power_sandwich six_binary k
  rw [hr] at hu
  refine ⟨by rw [rank_tensorPower,hr], le_antisymm (hv.trans
    (Nat.pow_le_pow_left (srr_le six_signed) k)) hu, ?_⟩
  simpa using tight_diagonal six_binary six_fooling k

theorem six_chi : chi six = 12 := by
  have eq : ∀ i j : Fin 6, (sixMask (5-i)).testBit j.val = !(sixMask i).testBit j.val := by
    decide
  have hf : Fooling (flipTable six) (fun i : Fin 6 => 5-i) id := by
    have he (i j : Fin 6) : flipTable six (5-i) j = six i j := by
      simp only [flipTable, Matrix.of_apply, six, eq]
      cases (sixMask i).testBit j.val <;> simp
    exact ⟨fun i => (he i i).trans (six_fooling.1 i),
      fun i j h => by rw [he,he]; exact six_fooling.2 i j h⟩
  have h0 := le_antisymm (nrr_le (sumTiles_rows (flip_binary six_binary)))
    (fooling_nrr (flip_binary six_binary) hf)
  have h1 := le_antisymm (nrr_le (sumTiles_rows six_binary)) (fooling_nrr six_binary six_fooling)
  rw [chi,h1,h0,Fintype.card_fin]

theorem six_cost : D six = 4 := by
  have h := partition_lower six_binary
  rw [six_chi, show Nat.clog 2 12 = 4 by decide] at h
  have card : Fintype.card (Fin 6) ≤ Fintype.card (Fin 3 → Bool) := by simp
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le card
  exact le_antisymm (D_le (sendRow six_binary 3 e
    (fun _ _ _ _ eq => congrArg six.row (e.injective eq)))) h

end LogRankSignedRectangleAndTensorSystems
