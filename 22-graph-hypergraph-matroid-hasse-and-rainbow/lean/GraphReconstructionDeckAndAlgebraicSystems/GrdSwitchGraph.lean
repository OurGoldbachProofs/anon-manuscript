import GraphReconstructionDeckAndAlgebraicSystems.GrdTwistBase
import GraphReconstructionDeckAndAlgebraicSystems.GrdAlgGraphPoly

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

abbrev Joint := Fin 14

def jointEdge (b : Bool) (i j : Joint) : Bool :=
  (twistEdges b).contains (i,j) || (twistEdges b).contains (j,i)

theorem jointLoop : ∀ b i, jointEdge b i i = false := by decide +kernel

def jointGraph (b : Bool) : SimpleGraph Joint where
  Adj i j := jointEdge b i j = true
  symm := ⟨by intro i j; simp [jointEdge, Bool.or_comm]⟩
  loopless := ⟨fun i => by simp [jointLoop]⟩

def jointMatrix (b : Bool) : Matrix Joint Joint ℤ :=
  Matrix.of fun i j => if jointEdge b i j then 1 else 0

def jointCompl (b : Bool) : Matrix Joint Joint ℤ :=
  Matrix.of fun i j => if i = j ∨ jointEdge b i j then 0 else 1

theorem jointAdj (b : Bool) [DecidableRel (jointGraph b).Adj] :
    (jointGraph b).adjMatrix ℤ = jointMatrix b := by
  ext i j
  rw [SimpleGraph.adjMatrix_apply]
  exact if_congr Iff.rfl rfl rfl

theorem jointAdjCompl (b : Bool) [DecidableRel (jointGraph b)ᶜ.Adj] :
    (jointGraph b)ᶜ.adjMatrix ℤ = jointCompl b := by
  ext i j
  rw [SimpleGraph.adjMatrix_apply]
  simp only [jointCompl, Matrix.of_apply]
  rw [← ite_not (i = j ∨ jointEdge b i j = true)]
  exact if_congr ((SimpleGraph.compl_adj _ _ _).trans not_or.symm) rfl rfl

end GraphReconstructionDeckAndAlgebraicSystems
