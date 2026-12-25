import OddElevenFirst
import OddElevenNext

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

namespace OddHilbert

def row93 : Row := ⟨9, 4, 93,
  [⟨7,4,10,8,0⟩, ⟨12553,9417,10,0,0⟩, ⟨357031,89260,5,4,0⟩]⟩

def row104 : Row := ⟨2, 7, 104,
  [⟨2,0,10,0,0⟩, ⟨3,2,5,0,0⟩, ⟨659108573,282475103,10,1,0⟩]⟩

def row115 : Row := ⟨-6, 1, 115,
  [⟨2,0,10,0,0⟩, ⟨13,7,10,10,0⟩, ⟨19,13,10,8,0⟩, ⟨19,13,10,8,0⟩, ⟨38653,38647,2,8,0⟩]⟩

theorem good93 : rowValid 11 2 1 row93 := by decide +kernel
#print axioms good93

theorem good104 : rowValid 11 2 1 row104 := by decide +kernel
#print axioms good104

theorem good115 : rowValid 11 2 1 row115 := by decide +kernel
#print axioms good115

def rows11 : List Row := [row5, row16, row27, row38, row49, row60, row71, row82, row93, row104, row115]

theorem table11 : certificate 11 2 459 8 1 left11 rows11 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simp only [rows11, List.forall_mem_cons, List.not_mem_nil, false_implies]
    exact ⟨good5, good16, good27, good38, good49, good60, good71, good82, good93, good104, good115, fun _ => trivial⟩

#print axioms table11
end OddHilbert
