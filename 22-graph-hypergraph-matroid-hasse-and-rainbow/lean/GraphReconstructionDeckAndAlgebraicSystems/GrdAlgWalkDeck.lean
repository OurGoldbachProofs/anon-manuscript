import GraphReconstructionDeckAndAlgebraicSystems.GrdAlgWordSupport
import GraphReconstructionDeckAndAlgebraicSystems.GrdAlgWalkExpansion

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type}

noncomputable def algAdj (G : SimpleGraph V) : Matrix V V ℕ := by
  classical
  exact G.adjMatrix ℕ

theorem algAdjEq (G : SimpleGraph V) [DecidableRel G.Adj] :
    algAdj G = G.adjMatrix ℕ := by
  unfold algAdj
  congr

def algOnes (V : Type) : Matrix V V ℕ := Matrix.of fun _ _ => 1

noncomputable def algFinal (b : Bool) (G : SimpleGraph V) : Matrix V V ℕ :=
  if b then algAdj G else algOnes V

theorem algWalkWeight (n : ℕ) (b : Bool) (G H : SimpleGraph V)
    (p : Equiv.Perm V) (f : Fin (n+1) → V)
    (hp : ∀ i j, G.Adj (f i) (f j) ↔ H.Adj (p (f i)) (p (f j))) :
    algWord (algAdj G) (algFinal b G) n f =
      algWord (algAdj H) (algFinal b H) n (p ∘ f) := by
  classical
  have he (i j) : algAdj G (f i) (f j) = algAdj H (p (f i)) (p (f j)) := by
    simp [algAdjEq, SimpleGraph.adjMatrix_apply, hp]
  cases b <;> simp [algWord, algFinal, algOnes, he]

variable [Fintype V] [DecidableEq V]

theorem algWalkTraceRecovery {G H : SimpleGraph V} (h : SameVDeck G H)
    (b : Bool) {n : ℕ} (hn : n+1 < Fintype.card V) :
    (algAdj G ^ n * algFinal b G).trace = (algAdj H ^ n * algFinal b H).trace := by
  rw [← algTraceExpansion, ← algTraceExpansion]
  exact algTupleRecovery (I := Fin (n+1)) h (by simpa using hn)
    (fun K => algWord (algAdj K) (algFinal b K) n) (algWalkWeight n b)

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem algTraceRecovery (h : SameVDeck G H) {n : ℕ} (hn : n < Fintype.card V) :
    (G.adjMatrix ℕ ^ n).trace = (H.adjMatrix ℕ ^ n).trace := by
  cases n with
  | zero => simp
  | succ k =>
    simpa only [algFinal, ite_true, algAdjEq, ← pow_succ] using algWalkTraceRecovery h true hn

theorem algWalkSumRecovery (h : SameVDeck G H) {n : ℕ} (hn : n+1 < Fintype.card V) :
    (∑ x, ∑ y, (G.adjMatrix ℕ ^ n) x y) = ∑ x, ∑ y, (H.adjMatrix ℕ ^ n) x y := by
  simpa [algFinal, algOnes, algAdjEq, Matrix.trace, Matrix.mul_apply] using
    algWalkTraceRecovery h false hn

theorem algClosedWalkRecovery (h : SameVDeck G H) {n : ℕ} (hn : n < Fintype.card V) :
    (∑ x, Fintype.card {p : G.Walk x x | p.length = n}) =
      ∑ x, Fintype.card {p : H.Walk x x | p.length = n} := by
  simpa [Matrix.trace, SimpleGraph.adjMatrix_pow_apply_eq_card_walk] using algTraceRecovery h hn

theorem algWalkCountRecovery (h : SameVDeck G H) {n : ℕ} (hn : n+1 < Fintype.card V) :
    (∑ x, ∑ y, Fintype.card {p : G.Walk x y | p.length = n}) =
      ∑ x, ∑ y, Fintype.card {p : H.Walk x y | p.length = n} := by
  simpa [SimpleGraph.adjMatrix_pow_apply_eq_card_walk] using algWalkSumRecovery h hn

end GraphReconstructionDeckAndAlgebraicSystems
