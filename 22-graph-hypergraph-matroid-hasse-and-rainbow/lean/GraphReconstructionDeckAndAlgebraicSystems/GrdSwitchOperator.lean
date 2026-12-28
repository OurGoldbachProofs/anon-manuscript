import GraphReconstructionDeckAndAlgebraicSystems.GrdSwitchGraph
import GraphReconstructionDeckAndAlgebraicSystems.GrdPrincipalTransport

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

-- Three times an orthogonal map. The active six by six block is J - 3P.
def switchOp (first : Bool) : Matrix Joint Joint ℤ :=
  Matrix.of fun i j =>
    let s := if first then 2 else 8
    if s ≤ i.val ∧ i.val < s + 6 ∧ s ≤ j.val ∧ j.val < s + 6 then
      if [5,3,4,1,2,0].getD (i.val - s) 0 = j.val - s then -2 else 1
    else if first ∧ i.val < 2 ∧ j.val < 2 then
      if i = j then 0 else 3
    else if i = j then 3 else 0

def fixingOp (v : Joint) := switchOp (decide (v.val ≥ 8))

theorem switchFixes : ∀ v i : Joint, i ≠ v → fixingOp v i v = 0 ∧ fixingOp v v i = 0 := by
  decide +kernel

theorem switchSquare (b : Bool) :
    switchOp b * switchOp b = (9 : ℤ) • (1 : Matrix Joint Joint ℤ) := by
  exact Matrix.ext ((show ∀ a : Bool, ∀ i j : Joint,
    (switchOp a * switchOp a) i j = ((9 : ℤ) • (1 : Matrix Joint Joint ℤ)) i j by
      decide +kernel) b)

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

theorem switchAdj (b : Bool) : Transports (switchOp b) (jointMatrix false) (jointMatrix true) := by
  refine ⟨switchSquare b, Matrix.ext ?_⟩
  exact (show ∀ a : Bool, ∀ i j : Joint,
    (jointMatrix false * switchOp a) i j = (switchOp a * jointMatrix true) i j by
      decide +kernel) b

theorem switchComplement (b : Bool) : Transports (switchOp b) (jointCompl false) (jointCompl true) := by
  refine ⟨switchSquare b, Matrix.ext ?_⟩
  exact (show ∀ a : Bool, ∀ i j : Joint,
    (jointCompl false * switchOp a) i j = (switchOp a * jointCompl true) i j by
      decide +kernel) b

def jointSeidel (b : Bool) := jointCompl b - jointMatrix b

theorem switchSeidel (b : Bool) :
    Transports (switchOp b) (jointSeidel false) (jointSeidel true) := by
  refine ⟨switchSquare b, ?_⟩
  unfold jointSeidel
  rw [sub_mul, mul_sub, (switchAdj b).2, (switchComplement b).2]

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

theorem switchPairedCard (v : Joint) :
    (algCardChi (jointGraph false) v, algCardChi (jointGraph false)ᶜ v) =
    (algCardChi (jointGraph true) v, algCardChi (jointGraph true)ᶜ v) := by
  classical
  simp only [algCardPrincipal, jointAdj, jointAdjCompl]
  exact Prod.ext (transportChar (dropTransport (switchAdj _) v (switchFixes v)))
    (transportChar (dropTransport (switchComplement _) v (switchFixes v)))

theorem switchClosed (k : ℕ) :
    (jointMatrix false ^ k).trace = (jointMatrix true ^ k).trace :=
  transportTrace (switchAdj false) k

theorem switchCardClosed (v : Joint) (k : ℕ) :
    (dropIndex (jointMatrix false) v ^ k).trace = (dropIndex (jointMatrix true) v ^ k).trace :=
  transportTrace (dropTransport (switchAdj _) v (switchFixes v)) k

theorem switchSeidelCard (v : Joint) :
    (dropIndex (jointSeidel false) v).charpoly = (dropIndex (jointSeidel true) v).charpoly :=
  transportChar (dropTransport (switchSeidel _) v (switchFixes v))

theorem switchSpectrum :
    (jointMatrix false).charpoly = (jointMatrix true).charpoly ∧
    (jointCompl false).charpoly = (jointCompl true).charpoly ∧
    (jointSeidel false).charpoly = (jointSeidel true).charpoly :=
  ⟨transportChar (switchAdj false), transportChar (switchComplement false),
    transportChar (switchSeidel false)⟩

end GraphReconstructionDeckAndAlgebraicSystems
