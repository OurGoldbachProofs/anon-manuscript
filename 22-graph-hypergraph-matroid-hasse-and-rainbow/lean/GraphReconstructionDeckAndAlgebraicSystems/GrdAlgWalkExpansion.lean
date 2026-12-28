import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.Trace

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V R : Type} [CommSemiring R]

-- A length-n word contributes n transition weights; B closes the word,
-- or contributes one for an unrestricted walk.
def algWord (A B : Matrix V V R) (n : ℕ) (f : Fin (n+1) → V) : R :=
  (∏ i : Fin n, A (f i.castSucc) (f i.succ)) * B (f (Fin.last n)) (f 0)

variable [Fintype V]

theorem algWordStep (A B : Matrix V V R) (n : ℕ) (f : Fin (n + 1) → V) :
    (∑ a : V, algWord A B (n+1) (Fin.cons a f)) = algWord A (B * A) n f := by
  have h : Fin.last (n+1) = (Fin.last n).succ := rfl
  simp only [algWord, Fin.prod_univ_succ, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ,
    Fin.castSucc_succ, h, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  change A a (f 0) * _ * B _ a = _
  ac_rfl

variable [DecidableEq V]

theorem algTraceExpansion (A B : Matrix V V R) (n : ℕ) :
    (∑ f : Fin (n+1) → V, algWord A B n f) = (A ^ n * B).trace := by
  induction n generalizing B with
  | zero =>
    rw [pow_zero, Matrix.one_mul]
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) V) _ _ ?_
    intro f
    rw [algWord, Fintype.prod_empty, one_mul]
    rfl
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+2) => V)), Fintype.sum_prod_type,
      Finset.sum_comm]
    simp only [Fin.consEquiv_apply, algWordStep, ih, ← Matrix.mul_assoc,
      Matrix.trace_mul_cycle, ← pow_succ']

end GraphReconstructionDeckAndAlgebraicSystems
