import MalleConjectureAndStackyTamagawaSystems.MstStrictJump

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {U X : Type*} [Group U] [MulAction U X]

def powerRelation (V : Subgroup U) : Setoid X := MulAction.orbitRel V X

theorem inPowerOrbit (V : Subgroup U) (x y : X) :
    powerRelation V x y ↔ ∃ g : U, g ∈ V ∧ g • y = x := by
  change (∃ g : V, g • y = x) ↔ _
  exact ⟨fun ⟨g, h⟩ => ⟨g, g.property, h⟩, fun ⟨g,h,e⟩ => ⟨⟨g,h⟩, e⟩⟩

theorem powerRefines {V U' : Subgroup U} (h : V ≤ U') (x y : X) :
    powerRelation V x y → powerRelation U' x y := by
  rw [inPowerOrbit, inPowerOrbit]
  exact fun ⟨u,hu,e⟩ => ⟨u,h hu,e⟩

theorem powerJumpIff [Finite X] {V U' : Subgroup U} (h : V ≤ U') :
    orbitNumber (powerRelation (X := X) U') < orbitNumber (powerRelation (X := X) V) ↔
      ∃ y : X, ∃ u : U, u ∈ U' ∧ ∀ v ∈ V, v • y ≠ u • y := by
  rw [strictJump _ _ (powerRefines h)]
  constructor
  · rintro ⟨x,y,e,hx⟩
    obtain ⟨u,hu,rfl⟩ := (inPowerOrbit U' x y).1 e
    exact ⟨y,u,hu,fun v hv ev => hx ((inPowerOrbit V _ _).2 ⟨v,hv,ev⟩)⟩
  · rintro ⟨y,u,hu,hv⟩
    refine ⟨u • y,y,(inPowerOrbit U' _ _).2 ⟨u,hu,rfl⟩,?_⟩
    intro e
    obtain ⟨v,hv',e'⟩ := (inPowerOrbit V _ _).1 e
    exact hv v hv' e'

end MalleConjectureAndStackyTamagawaSystems
