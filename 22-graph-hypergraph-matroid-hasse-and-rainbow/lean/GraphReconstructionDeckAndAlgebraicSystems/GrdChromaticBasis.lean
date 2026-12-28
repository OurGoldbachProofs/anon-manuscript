import GraphReconstructionDeckAndAlgebraicSystems.GrdPalette
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Field.Rat
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V]

noncomputable def chromaticPolynomial (G : SimpleGraph V) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (Fintype.card V + 1),
    descPochhammer ℚ k * Polynomial.C ((ontoPaint G (Fin k) : ℚ) / k.factorial)

theorem chromaticReconstruction {G H : SimpleGraph V} (hn : 3 ≤ Fintype.card V)
    (h : SameVDeck G H) : chromaticPolynomial G = chromaticPolynomial H := by
  classical
  unfold chromaticPolynomial
  exact Finset.sum_congr rfl fun k _ => by rw [ontoRecovery hn h (Fin k)]

theorem chromaticExpansion (G : SimpleGraph V) (r : ℕ) :
    (chromaticPolynomial G).eval (r : ℚ) =
      ((∑ k ∈ Finset.range (Fintype.card V + 1), r.choose k * ontoPaint G (Fin k) : ℕ) : ℚ) := by
  rw [chromaticPolynomial, Polynomial.eval_finsetSum, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Polynomial.eval_mul, Polynomial.eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, Nat.cast_mul,
    mul_comm (k.factorial : ℚ), mul_assoc, mul_div_cancel₀]
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V]

def validColorEquiv (G : SimpleGraph V) (r : ℕ) :
    G.Coloring (Fin r) ≃ {c : V → Fin r // GoodPaint G c} where
  toFun c := ⟨c, fun _ _ h => c.valid h⟩
  invFun c := SimpleGraph.Coloring.mk c.val (fun {a b} => c.property a b)
  left_inv _ := rfl
  right_inv _ := rfl

theorem chromaticEvaluation (G : SimpleGraph V) (r : ℕ) :
    (chromaticPolynomial G).eval (r : ℚ) = (Nat.card (G.Coloring (Fin r)) : ℚ) := by
  rw [chromaticExpansion, Nat.card_congr (validColorEquiv G r), paintChoose]

theorem coloringRecovery {G H : SimpleGraph V} (hn : 3 ≤ Fintype.card V)
    (h : SameVDeck G H) (r : ℕ) : Nat.card (G.Coloring (Fin r)) = Nat.card (H.Coloring (Fin r)) := by
  exact Nat.cast_injective (R := ℚ) (by
    rw [← chromaticEvaluation, ← chromaticEvaluation, chromaticReconstruction hn h])

end GraphReconstructionDeckAndAlgebraicSystems
