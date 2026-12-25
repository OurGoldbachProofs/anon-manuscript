import OddTapes

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

namespace OddHilbert

def left11 : List Entry := [⟨3,2,5,0,0⟩, ⟨3,2,5,0,0⟩, ⟨3,2,5,0,0⟩, ⟨17,8,10,8,0⟩]

def row5 : Row := ⟨5, 1, 5,
  [⟨3,2,5,0,0⟩, ⟨3,2,5,0,0⟩, ⟨3,2,5,0,0⟩, ⟨37,5,5,1,0⟩, ⟨37,5,5,1,0⟩, ⟨1321,5,1,10,0⟩]⟩

def row16 : Row := ⟨7, 8, 16,
  [⟨3,2,5,0,0⟩, ⟨557,349,10,1,0⟩, ⟨9097871,7960638,10,0,0⟩]⟩

def row27 : Row := ⟨1, 9, 27,
  [⟨7,4,10,8,0⟩, ⟨439,244,2,2,0⟩, ⟨607,135,10,10,0⟩, ⟨33647,26170,5,3,0⟩]⟩

def row38 : Row := ⟨-7, 3, 38,
  [⟨1977681037,659227010,10,1,0⟩]⟩

theorem good5 : rowValid 11 2 1 row5 := by decide +kernel
#print axioms good5

theorem good16 : rowValid 11 2 1 row16 := by decide +kernel
#print axioms good16

theorem good27 : rowValid 11 2 1 row27 := by decide +kernel
#print axioms good27

theorem good38 : rowValid 11 2 1 row38 := by decide +kernel
#print axioms good38
end OddHilbert
