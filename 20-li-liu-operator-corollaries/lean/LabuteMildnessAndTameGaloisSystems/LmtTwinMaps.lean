import LabuteMildnessAndTameGaloisSystems.LmtTwinAction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {p c m d : ℕ}

def toShort : twin p c m d →* Rotor p 3 where
  toFun a := a.val.1
  map_one' := rfl
  map_mul' _ _ := rfl

def toLong : twin p c m d →* Rotor p c where
  toFun a := a.val.2.1
  map_one' := rfl
  map_mul' _ _ := rfl

def toMarks : twin p c m d →* Marks p m d where
  toFun a := a.val.2.2
  map_one' := rfl
  map_mul' _ _ := rfl

theorem twin_ext {g h : twin p c m d} (a : toShort g = toShort h)
    (b : toLong g = toLong h) (z : toMarks g = toMarks h) : g = h :=
  Subtype.ext (Prod.ext a (Prod.ext b z))

theorem inertia_projections (i : Places d) :
    toShort (inertia p c m i) = shortAt p i ∧ toLong (inertia p c m i) = longAt p c i ∧
    (toMarks (inertia p c m i)).1.toAdd = Pi.single i 1 := ⟨rfl,rfl,rfl⟩

end LabuteMildnessAndTameGaloisSystems

end
