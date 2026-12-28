import BostonMarkinMinimalRamificationLifting.BmrDiagonal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

variable {c m d : ℕ}

def toJet : model c m d →* Jet where
  toFun a := a.val.1
  map_one' := rfl
  map_mul' _ _ := rfl

def toRotor : model c m d →* Rotor c where
  toFun a := a.val.2.1
  map_one' := rfl
  map_mul' _ _ := rfl

def toMarks : model c m d →* Markings m d where
  toFun a := a.val.2.2
  map_one' := rfl
  map_mul' _ _ := rfl

theorem diagonal_ext {g h : model c m d} (a : toJet g = toJet h)
    (b : toRotor g = toRotor h) (z : toMarks g = toMarks h) : g = h :=
  Subtype.ext (Prod.ext a (Prod.ext b z))

theorem inertia_projections (i : Places d) :
    toJet (inertia c m i) = symbolAt i ∧ toRotor (inertia c m i) = motionAt c i ∧
    (toMarks (inertia c m i)).1.toAdd = Pi.single i 1 := ⟨rfl,rfl,rfl⟩

end BostonMarkinMinimalRamificationLifting

end
