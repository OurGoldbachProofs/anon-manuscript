import OddTapes

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

namespace OddHilbert

def row49 : Row := ⟨3, 5, 49,
  [⟨97479103,77983283,10,1,0⟩]⟩

def row60 : Row := ⟨-1, 2, 60,
  [⟨17,8,10,8,0⟩, ⟨241,120,2,4,0⟩]⟩

def row71 : Row := ⟨-8, 5, 71,
  [⟨2,0,10,0,0⟩, ⟨3,2,5,0,0⟩, ⟨7,4,10,8,0⟩, ⟨29,10,10,6,0⟩, ⟨61,35,10,3,0⟩, ⟨116929,46770,2,6,0⟩]⟩

def row82 : Row := ⟨4, 3, 82,
  [⟨2,0,10,0,0⟩, ⟨5,3,5,7,0⟩, ⟨384001,256002,10,5,0⟩]⟩

theorem good49 : rowValid 11 2 1 row49 := by decide +kernel
#print axioms good49

theorem good60 : rowValid 11 2 1 row60 := by decide +kernel
#print axioms good60

theorem good71 : rowValid 11 2 1 row71 := by decide +kernel
#print axioms good71

theorem good82 : rowValid 11 2 1 row82 := by decide +kernel
#print axioms good82
end OddHilbert
