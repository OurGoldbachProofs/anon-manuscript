import NoetherCalogeroMoserAndBrauerObstructions.NcmCAction
import NoetherCalogeroMoserAndBrauerObstructions.NcmCIndependence
import NoetherCalogeroMoserAndBrauerObstructions.NcmCFixedField

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions.Cyclic

open IntermediateField

variable (k : Type*) [Field k] (n : ℕ) [NeZero n]

/-- The regular cyclic invariant field, using the generator i ↦ i − 1. -/
noncomputable def regularField : IntermediateField k (RationalField k n) :=
  fixedField (Subgroup.zpowers (rotation k n))

noncomputable def fischerFamily (a : k) (j : Fin n) : RationalField k n :=
  parameters (frequency (algebraMap k (RationalField k n) a) (coordinate k n)) j

theorem fischerField {a : k} (ha : IsPrimitiveRoot a n) :
    regularField k n = adjoin k (Set.range (fischerFamily k n a)) :=
  cyclicFieldFormula ha (rotateCoordinate k n) (independentCoordinate k n).linearIndependent
    (coordinateGenerate k n)

theorem fischerIndependent {a : k} (ha : IsPrimitiveRoot a n) :
    AlgebraicIndependent k (fischerFamily k n a) :=
  independentParameters ha (coordinate k n) (independentCoordinate k n) (coordinateGenerate k n)

/-- An explicit form of Fischer's theorem for the cyclic regular action. -/
noncomputable def fischerEquiv {a : k} (ha : IsPrimitiveRoot a n) :
    RationalField k n ≃ₐ[k] ↥(regularField k n) :=
  (fischerIndependent k n ha).aevalEquivField.trans (equivOfEq (fischerField k n ha).symm)

theorem cyclicPurelyTranscendental {a : k} (ha : IsPrimitiveRoot a n) :
    Nonempty (↥(regularField k n) ≃ₐ[k] FractionRing (MvPolynomial (Fin n) k)) :=
  ⟨(fischerEquiv k n ha).symm⟩

end NoetherCalogeroMoserAndBrauerObstructions.Cyclic
