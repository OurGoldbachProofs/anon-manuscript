import GraphReconstructionDeckAndAlgebraicSystems.GrdSwitchOperator
import GraphReconstructionDeckAndAlgebraicSystems.GrdSwitchObstruction
import GraphReconstructionDeckAndAlgebraicSystems.GrdTwistDeck

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

noncomputable def jointProfile (b : Bool) (v : Joint) :=
  ((algCardChi (jointGraph b) v, algCardChi (jointGraph b)ᶜ v),
    (dropIndex (jointSeidel b) v).charpoly,
    (fun k : ℕ => (dropIndex (jointMatrix b) v ^ k).trace),
    twistTutte (twistEnds b) (twistActive b v.castSucc))

theorem jointProfile_eq : jointProfile false = jointProfile true := by
  funext v
  unfold jointProfile
  rw [switchPairedCard, switchSeidelCard, twistTutteCard]
  exact congrArg (fun f : ℕ → ℤ => (_, _, f, _)) (funext (switchCardClosed v))

noncomputable def jointDeck (b : Bool) :=
  Finset.univ.val.map (jointProfile b)

theorem augmentedWall :
    ¬ Nonempty (jointGraph false ≃g jointGraph true) ∧
    jointDeck false = jointDeck true ∧
    (jointSeidel false).charpoly = (jointSeidel true).charpoly ∧
    (∀ k : ℕ, (jointMatrix false ^ k).trace = (jointMatrix true ^ k).trace) ∧
    twistTutte (twistEnds false) Finset.univ = twistTutte (twistEnds true) Finset.univ :=
  ⟨jointNoniso, congrArg (fun f => Finset.univ.val.map f) jointProfile_eq,
    switchSpectrum.2.2, switchClosed, twistWholeTutte⟩

end GraphReconstructionDeckAndAlgebraicSystems
