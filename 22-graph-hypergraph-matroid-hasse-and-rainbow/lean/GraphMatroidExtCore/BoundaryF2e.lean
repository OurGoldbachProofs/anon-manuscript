import GraphMatroidExtCore.HeteroGrid
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace GraphMatroidExt
open Finset Matrix

variable {K I T J : Type*} [Field K] [Fintype K] [Fintype I] [Fintype T] [Fintype J]

def selector (z : K) : K := 1 - z ^ (Fintype.card K - 1)

theorem selectorTest (z : K) : selector z ≠ 0 ↔ z = 0 := by
  by_cases hz : z = 0
  · have hs : Fintype.card K - 1 ≠ 0 := by have := Fintype.one_lt_card (α := K); omega
    simp [selector,hz,hs]
  · simp [selector,FiniteField.pow_card_sub_one_eq_one _ hz,hz]

def masked (L : Matrix J I K) (b : J → K) (f : (I → K) → K) (x : I → K) :=
  f x * ∏ j, selector (L.mulVec x j - b j)

theorem maskSpec (L : Matrix J I K) (b : J → K) (f : (I → K) → K) (x : I → K) :
    masked L b f x ≠ 0 ↔ L.mulVec x = b ∧ f x ≠ 0 := by
  simp only [masked, mul_ne_zero_iff, prod_ne_zero_iff, selectorTest, sub_eq_zero,
    mem_univ, forall_true_left, funext_iff, and_comm]

theorem boundaryF2e (L : Matrix J I K) (b : J → K)
    (f : (I → K) → K) (m r : I → ℕ)
    (hq : ∀ i, m i * r i = Fintype.card K) (hm : ∀ i, 1 < m i)
    (c : T → K) (d : T → I → ℕ) (hd : ∀ t i, d t i + 1 < Fintype.card K + m i)
    (expand : ∀ x, sumTerms c d x = masked L b f x) :
    (∃ x, L.mulVec x = b ∧ f x ≠ 0) ↔
      ∃ a, (jetForm m (fun i => MvPolynomial.X i ^ r i) c d).coeff a ≠ 0 := by
  simp_rw [← maskSpec, ← expand]
  exact heterogeneous m r hq hm c d hd

theorem matrixSwitch {D : Type*} [Fintype D] [DecidableEq D] (L : Matrix J I K) (b : J → K)
    (M : (I → K) → Matrix D D K) (m r : I → ℕ)
    (hq : ∀ i, m i * r i = Fintype.card K) (hm : ∀ i, 1 < m i)
    (c : T → K) (d : T → I → ℕ) (hd : ∀ t i, d t i + 1 < Fintype.card K + m i)
    (expand : ∀ x, sumTerms c d x = masked L b (fun z => (M z).det) x) :
    (∃ x, L.mulVec x = b ∧ (M x).det ≠ 0) ↔
      ∃ a, (jetForm m (fun i => MvPolynomial.X i ^ r i) c d).coeff a ≠ 0 :=
  boundaryF2e L b _ m r hq hm c d hd expand

end GraphMatroidExt
