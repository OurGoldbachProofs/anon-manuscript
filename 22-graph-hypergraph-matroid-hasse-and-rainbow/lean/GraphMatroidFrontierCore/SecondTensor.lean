import GraphMatroidFrontierCore.FiveTensor
namespace GraphMatroidFrontier
namespace Companion
open Tensor
set_option maxRecDepth 4096
set_option maxHeartbeats 12000000

-- Alternating forms for planes (2,4,1,23,8), third basis (1,2,8,16,31).
def r00 (_v : Vec) : Vec := ⟨0, 0, 0, 0, 0⟩
def r01 (_v : Vec) : Vec := ⟨0, 0, 0, 0, 0⟩
def r02 (v : Vec) : Vec := ⟨0, 0, v.e, 0, v.c⟩
def r03 (v : Vec) : Vec := ⟨0, 0, v.d, v.c, 0⟩
def r04 (v : Vec) : Vec := ⟨0, 0, (v.d ^^^ v.e), (v.c ^^^ v.e), (v.c ^^^ v.d)⟩
def r10 (v : Vec) : Vec := ⟨0, 0, 0, v.e, v.d⟩
def r11 (_v : Vec) : Vec := ⟨0, 0, 0, 0, 0⟩
def r12 (v : Vec) : Vec := ⟨v.e, 0, 0, 0, v.a⟩
def r13 (v : Vec) : Vec := ⟨v.d, 0, 0, v.a, 0⟩
def r14 (v : Vec) : Vec := ⟨(v.d ^^^ v.e), 0, 0, (v.a ^^^ v.e), (v.a ^^^ v.d)⟩
def r20 (_v : Vec) : Vec := ⟨0, 0, 0, 0, 0⟩
def r21 (v : Vec) : Vec := ⟨0, 0, 0, v.e, v.d⟩
def r22 (v : Vec) : Vec := ⟨0, v.e, 0, 0, v.b⟩
def r23 (v : Vec) : Vec := ⟨0, v.d, 0, v.b, 0⟩
def r24 (v : Vec) : Vec := ⟨0, (v.d ^^^ v.e), 0, (v.b ^^^ v.e), (v.b ^^^ v.d)⟩
def r30 (v : Vec) : Vec := ⟨0, (v.c ^^^ v.e), (v.b ^^^ v.e), 0, (v.b ^^^ v.c)⟩
def r31 (v : Vec) : Vec := ⟨(v.c ^^^ v.e), 0, (v.a ^^^ v.e), 0, (v.a ^^^ v.c)⟩
def r32 (_v : Vec) : Vec := ⟨0, 0, 0, 0, 0⟩
def r33 (v : Vec) : Vec := ⟨(v.b ^^^ v.c), (v.a ^^^ v.c), (v.a ^^^ v.b), 0, 0⟩
def r34 (_v : Vec) : Vec := ⟨0, 0, 0, 0, 0⟩
def r40 (v : Vec) : Vec := ⟨0, v.c, v.b, 0, 0⟩
def r41 (v : Vec) : Vec := ⟨v.c, 0, v.a, 0, 0⟩
def r42 (_v : Vec) : Vec := ⟨0, 0, 0, 0, 0⟩
def r43 (_v : Vec) : Vec := ⟨0, 0, 0, 0, 0⟩
def r44 (v : Vec) : Vec := ⟨(v.b ^^^ v.c), (v.a ^^^ v.c), (v.a ^^^ v.b), 0, 0⟩

def batch0 :=
  det (r02 (slot 1)) (r10 (slot 5)) (r21 (slot 25)) (r33 (slot 125)) (r44 (slot 625)) ^^^
  det (r02 (slot 1)) (r10 (slot 5)) (r33 (slot 25)) (r21 (slot 125)) (r44 (slot 625)) ^^^
  det (r10 (slot 1)) (r02 (slot 5)) (r21 (slot 25)) (r33 (slot 125)) (r44 (slot 625)) ^^^
  det (r10 (slot 1)) (r02 (slot 5)) (r33 (slot 25)) (r21 (slot 125)) (r44 (slot 625)) ^^^
  det (r10 (slot 1)) (r02 (slot 5)) (r33 (slot 25)) (r44 (slot 125)) (r21 (slot 625)) ^^^
  det (r33 (slot 1)) (r10 (slot 5)) (r02 (slot 25)) (r44 (slot 125)) (r21 (slot 625)) ^^^
  det (r33 (slot 1)) (r10 (slot 5)) (r44 (slot 25)) (r02 (slot 125)) (r21 (slot 625)) ^^^
  det (r02 (slot 1)) (r10 (slot 5)) (r23 (slot 25)) (r31 (slot 125)) (r44 (slot 625)) ^^^
  det (r02 (slot 1)) (r10 (slot 5)) (r44 (slot 25)) (r23 (slot 125)) (r31 (slot 625)) ^^^
  det (r02 (slot 1)) (r10 (slot 5)) (r31 (slot 25)) (r44 (slot 125)) (r23 (slot 625))

def batch1 :=
  det (r02 (slot 1)) (r44 (slot 5)) (r10 (slot 25)) (r23 (slot 125)) (r31 (slot 625)) ^^^
  det (r02 (slot 1)) (r31 (slot 5)) (r10 (slot 25)) (r44 (slot 125)) (r23 (slot 625)) ^^^
  det (r02 (slot 1)) (r31 (slot 5)) (r23 (slot 25)) (r10 (slot 125)) (r44 (slot 625)) ^^^
  det (r02 (slot 1)) (r44 (slot 5)) (r23 (slot 25)) (r10 (slot 125)) (r31 (slot 625)) ^^^
  det (r02 (slot 1)) (r31 (slot 5)) (r23 (slot 25)) (r44 (slot 125)) (r10 (slot 625)) ^^^
  det (r02 (slot 1)) (r44 (slot 5)) (r23 (slot 25)) (r31 (slot 125)) (r10 (slot 625)) ^^^
  det (r02 (slot 1)) (r44 (slot 5)) (r31 (slot 25)) (r23 (slot 125)) (r10 (slot 625)) ^^^
  det (r10 (slot 1)) (r02 (slot 5)) (r23 (slot 25)) (r31 (slot 125)) (r44 (slot 625)) ^^^
  det (r10 (slot 1)) (r02 (slot 5)) (r23 (slot 25)) (r44 (slot 125)) (r31 (slot 625)) ^^^
  det (r10 (slot 1)) (r02 (slot 5)) (r31 (slot 25)) (r23 (slot 125)) (r44 (slot 625))

def batch2 :=
  det (r31 (slot 1)) (r02 (slot 5)) (r10 (slot 25)) (r23 (slot 125)) (r44 (slot 625)) ^^^
  det (r44 (slot 1)) (r02 (slot 5)) (r10 (slot 25)) (r31 (slot 125)) (r23 (slot 625)) ^^^
  det (r44 (slot 1)) (r02 (slot 5)) (r23 (slot 25)) (r10 (slot 125)) (r31 (slot 625)) ^^^
  det (r31 (slot 1)) (r02 (slot 5)) (r44 (slot 25)) (r10 (slot 125)) (r23 (slot 625)) ^^^
  det (r23 (slot 1)) (r02 (slot 5)) (r31 (slot 25)) (r44 (slot 125)) (r10 (slot 625)) ^^^
  det (r23 (slot 1)) (r02 (slot 5)) (r44 (slot 25)) (r31 (slot 125)) (r10 (slot 625)) ^^^
  det (r44 (slot 1)) (r02 (slot 5)) (r31 (slot 25)) (r23 (slot 125)) (r10 (slot 625)) ^^^
  det (r10 (slot 1)) (r31 (slot 5)) (r02 (slot 25)) (r23 (slot 125)) (r44 (slot 625)) ^^^
  det (r10 (slot 1)) (r44 (slot 5)) (r02 (slot 25)) (r23 (slot 125)) (r31 (slot 625)) ^^^
  det (r31 (slot 1)) (r10 (slot 5)) (r02 (slot 25)) (r23 (slot 125)) (r44 (slot 625))

def batch3 :=
  det (r44 (slot 1)) (r10 (slot 5)) (r02 (slot 25)) (r23 (slot 125)) (r31 (slot 625)) ^^^
  det (r23 (slot 1)) (r31 (slot 5)) (r02 (slot 25)) (r10 (slot 125)) (r44 (slot 625)) ^^^
  det (r31 (slot 1)) (r23 (slot 5)) (r02 (slot 25)) (r10 (slot 125)) (r44 (slot 625)) ^^^
  det (r44 (slot 1)) (r31 (slot 5)) (r02 (slot 25)) (r10 (slot 125)) (r23 (slot 625)) ^^^
  det (r23 (slot 1)) (r31 (slot 5)) (r02 (slot 25)) (r44 (slot 125)) (r10 (slot 625)) ^^^
  det (r23 (slot 1)) (r44 (slot 5)) (r02 (slot 25)) (r31 (slot 125)) (r10 (slot 625)) ^^^
  det (r10 (slot 1)) (r23 (slot 5)) (r44 (slot 25)) (r02 (slot 125)) (r31 (slot 625)) ^^^
  det (r10 (slot 1)) (r31 (slot 5)) (r44 (slot 25)) (r02 (slot 125)) (r23 (slot 625)) ^^^
  det (r23 (slot 1)) (r10 (slot 5)) (r31 (slot 25)) (r02 (slot 125)) (r44 (slot 625)) ^^^
  det (r23 (slot 1)) (r10 (slot 5)) (r44 (slot 25)) (r02 (slot 125)) (r31 (slot 625))

def batch4 :=
  det (r31 (slot 1)) (r10 (slot 5)) (r23 (slot 25)) (r02 (slot 125)) (r44 (slot 625)) ^^^
  det (r44 (slot 1)) (r10 (slot 5)) (r23 (slot 25)) (r02 (slot 125)) (r31 (slot 625)) ^^^
  det (r44 (slot 1)) (r23 (slot 5)) (r10 (slot 25)) (r02 (slot 125)) (r31 (slot 625)) ^^^
  det (r31 (slot 1)) (r44 (slot 5)) (r10 (slot 25)) (r02 (slot 125)) (r23 (slot 625)) ^^^
  det (r44 (slot 1)) (r31 (slot 5)) (r10 (slot 25)) (r02 (slot 125)) (r23 (slot 625)) ^^^
  det (r23 (slot 1)) (r44 (slot 5)) (r31 (slot 25)) (r02 (slot 125)) (r10 (slot 625)) ^^^
  det (r44 (slot 1)) (r23 (slot 5)) (r31 (slot 25)) (r02 (slot 125)) (r10 (slot 625)) ^^^
  det (r10 (slot 1)) (r23 (slot 5)) (r31 (slot 25)) (r44 (slot 125)) (r02 (slot 625)) ^^^
  det (r10 (slot 1)) (r23 (slot 5)) (r44 (slot 25)) (r31 (slot 125)) (r02 (slot 625)) ^^^
  det (r10 (slot 1)) (r31 (slot 5)) (r44 (slot 25)) (r23 (slot 125)) (r02 (slot 625))

def batch5 :=
  det (r23 (slot 1)) (r10 (slot 5)) (r31 (slot 25)) (r44 (slot 125)) (r02 (slot 625)) ^^^
  det (r31 (slot 1)) (r10 (slot 5)) (r23 (slot 25)) (r44 (slot 125)) (r02 (slot 625)) ^^^
  det (r31 (slot 1)) (r10 (slot 5)) (r44 (slot 25)) (r23 (slot 125)) (r02 (slot 625)) ^^^
  det (r31 (slot 1)) (r23 (slot 5)) (r10 (slot 25)) (r44 (slot 125)) (r02 (slot 625)) ^^^
  det (r31 (slot 1)) (r44 (slot 5)) (r10 (slot 25)) (r23 (slot 125)) (r02 (slot 625)) ^^^
  det (r23 (slot 1)) (r31 (slot 5)) (r44 (slot 25)) (r10 (slot 125)) (r02 (slot 625)) ^^^
  det (r44 (slot 1)) (r23 (slot 5)) (r31 (slot 25)) (r10 (slot 125)) (r02 (slot 625)) ^^^
  det (r02 (slot 1)) (r10 (slot 5)) (r24 (slot 25)) (r33 (slot 125)) (r41 (slot 625)) ^^^
  det (r02 (slot 1)) (r10 (slot 5)) (r24 (slot 25)) (r41 (slot 125)) (r33 (slot 625)) ^^^
  det (r02 (slot 1)) (r10 (slot 5)) (r33 (slot 25)) (r24 (slot 125)) (r41 (slot 625))

def batch6 :=
  det (r02 (slot 1)) (r10 (slot 5)) (r41 (slot 25)) (r24 (slot 125)) (r33 (slot 625)) ^^^
  det (r02 (slot 1)) (r10 (slot 5)) (r33 (slot 25)) (r41 (slot 125)) (r24 (slot 625)) ^^^
  det (r02 (slot 1)) (r24 (slot 5)) (r10 (slot 25)) (r33 (slot 125)) (r41 (slot 625)) ^^^
  det (r02 (slot 1)) (r41 (slot 5)) (r10 (slot 25)) (r24 (slot 125)) (r33 (slot 625)) ^^^
  det (r02 (slot 1)) (r24 (slot 5)) (r41 (slot 25)) (r10 (slot 125)) (r33 (slot 625)) ^^^
  det (r02 (slot 1)) (r33 (slot 5)) (r24 (slot 25)) (r10 (slot 125)) (r41 (slot 625)) ^^^
  det (r02 (slot 1)) (r41 (slot 5)) (r24 (slot 25)) (r10 (slot 125)) (r33 (slot 625)) ^^^
  det (r02 (slot 1)) (r41 (slot 5)) (r33 (slot 25)) (r10 (slot 125)) (r24 (slot 625)) ^^^
  det (r02 (slot 1)) (r33 (slot 5)) (r24 (slot 25)) (r41 (slot 125)) (r10 (slot 625)) ^^^
  det (r02 (slot 1)) (r33 (slot 5)) (r41 (slot 25)) (r24 (slot 125)) (r10 (slot 625))

def batch7 :=
  det (r02 (slot 1)) (r41 (slot 5)) (r33 (slot 25)) (r24 (slot 125)) (r10 (slot 625)) ^^^
  det (r10 (slot 1)) (r02 (slot 5)) (r24 (slot 25)) (r33 (slot 125)) (r41 (slot 625)) ^^^
  det (r10 (slot 1)) (r02 (slot 5)) (r24 (slot 25)) (r41 (slot 125)) (r33 (slot 625)) ^^^
  det (r24 (slot 1)) (r02 (slot 5)) (r10 (slot 25)) (r33 (slot 125)) (r41 (slot 625)) ^^^
  det (r41 (slot 1)) (r02 (slot 5)) (r10 (slot 25)) (r24 (slot 125)) (r33 (slot 625)) ^^^
  det (r24 (slot 1)) (r02 (slot 5)) (r41 (slot 25)) (r10 (slot 125)) (r33 (slot 625)) ^^^
  det (r24 (slot 1)) (r02 (slot 5)) (r41 (slot 25)) (r33 (slot 125)) (r10 (slot 625)) ^^^
  det (r33 (slot 1)) (r02 (slot 5)) (r24 (slot 25)) (r41 (slot 125)) (r10 (slot 625)) ^^^
  det (r33 (slot 1)) (r02 (slot 5)) (r41 (slot 25)) (r24 (slot 125)) (r10 (slot 625)) ^^^
  det (r10 (slot 1)) (r41 (slot 5)) (r02 (slot 25)) (r24 (slot 125)) (r33 (slot 625))

def batch8 :=
  det (r10 (slot 1)) (r33 (slot 5)) (r02 (slot 25)) (r41 (slot 125)) (r24 (slot 625)) ^^^
  det (r10 (slot 1)) (r41 (slot 5)) (r02 (slot 25)) (r33 (slot 125)) (r24 (slot 625)) ^^^
  det (r24 (slot 1)) (r10 (slot 5)) (r02 (slot 25)) (r33 (slot 125)) (r41 (slot 625)) ^^^
  det (r33 (slot 1)) (r10 (slot 5)) (r02 (slot 25)) (r24 (slot 125)) (r41 (slot 625)) ^^^
  det (r41 (slot 1)) (r10 (slot 5)) (r02 (slot 25)) (r24 (slot 125)) (r33 (slot 625)) ^^^
  det (r33 (slot 1)) (r10 (slot 5)) (r02 (slot 25)) (r41 (slot 125)) (r24 (slot 625)) ^^^
  det (r41 (slot 1)) (r10 (slot 5)) (r02 (slot 25)) (r33 (slot 125)) (r24 (slot 625)) ^^^
  det (r41 (slot 1)) (r24 (slot 5)) (r02 (slot 25)) (r10 (slot 125)) (r33 (slot 625)) ^^^
  det (r24 (slot 1)) (r41 (slot 5)) (r02 (slot 25)) (r33 (slot 125)) (r10 (slot 625)) ^^^
  det (r41 (slot 1)) (r24 (slot 5)) (r02 (slot 25)) (r33 (slot 125)) (r10 (slot 625))

def batch9 :=
  det (r33 (slot 1)) (r41 (slot 5)) (r02 (slot 25)) (r24 (slot 125)) (r10 (slot 625)) ^^^
  det (r10 (slot 1)) (r24 (slot 5)) (r33 (slot 25)) (r02 (slot 125)) (r41 (slot 625)) ^^^
  det (r10 (slot 1)) (r24 (slot 5)) (r41 (slot 25)) (r02 (slot 125)) (r33 (slot 625)) ^^^
  det (r10 (slot 1)) (r33 (slot 5)) (r24 (slot 25)) (r02 (slot 125)) (r41 (slot 625)) ^^^
  det (r10 (slot 1)) (r41 (slot 5)) (r24 (slot 25)) (r02 (slot 125)) (r33 (slot 625)) ^^^
  det (r10 (slot 1)) (r33 (slot 5)) (r41 (slot 25)) (r02 (slot 125)) (r24 (slot 625)) ^^^
  det (r24 (slot 1)) (r10 (slot 5)) (r33 (slot 25)) (r02 (slot 125)) (r41 (slot 625)) ^^^
  det (r41 (slot 1)) (r10 (slot 5)) (r24 (slot 25)) (r02 (slot 125)) (r33 (slot 625)) ^^^
  det (r24 (slot 1)) (r33 (slot 5)) (r10 (slot 25)) (r02 (slot 125)) (r41 (slot 625)) ^^^
  det (r33 (slot 1)) (r41 (slot 5)) (r10 (slot 25)) (r02 (slot 125)) (r24 (slot 625))

def batch10 :=
  det (r24 (slot 1)) (r33 (slot 5)) (r41 (slot 25)) (r02 (slot 125)) (r10 (slot 625)) ^^^
  det (r24 (slot 1)) (r41 (slot 5)) (r33 (slot 25)) (r02 (slot 125)) (r10 (slot 625)) ^^^
  det (r41 (slot 1)) (r24 (slot 5)) (r33 (slot 25)) (r02 (slot 125)) (r10 (slot 625)) ^^^
  det (r10 (slot 1)) (r24 (slot 5)) (r41 (slot 25)) (r33 (slot 125)) (r02 (slot 625)) ^^^
  det (r10 (slot 1)) (r33 (slot 5)) (r41 (slot 25)) (r24 (slot 125)) (r02 (slot 625)) ^^^
  det (r41 (slot 1)) (r10 (slot 5)) (r24 (slot 25)) (r33 (slot 125)) (r02 (slot 625)) ^^^
  det (r33 (slot 1)) (r10 (slot 5)) (r41 (slot 25)) (r24 (slot 125)) (r02 (slot 625)) ^^^
  det (r24 (slot 1)) (r33 (slot 5)) (r10 (slot 25)) (r41 (slot 125)) (r02 (slot 625)) ^^^
  det (r33 (slot 1)) (r41 (slot 5)) (r10 (slot 25)) (r24 (slot 125)) (r02 (slot 625)) ^^^
  det (r02 (slot 1)) (r13 (slot 5)) (r30 (slot 25)) (r21 (slot 125)) (r44 (slot 625))

def batch11 :=
  det (r02 (slot 1)) (r13 (slot 5)) (r30 (slot 25)) (r44 (slot 125)) (r21 (slot 625)) ^^^
  det (r02 (slot 1)) (r21 (slot 5)) (r13 (slot 25)) (r44 (slot 125)) (r30 (slot 625)) ^^^
  det (r02 (slot 1)) (r30 (slot 5)) (r13 (slot 25)) (r21 (slot 125)) (r44 (slot 625)) ^^^
  det (r02 (slot 1)) (r44 (slot 5)) (r13 (slot 25)) (r30 (slot 125)) (r21 (slot 625)) ^^^
  det (r02 (slot 1)) (r21 (slot 5)) (r30 (slot 25)) (r13 (slot 125)) (r44 (slot 625)) ^^^
  det (r02 (slot 1)) (r21 (slot 5)) (r44 (slot 25)) (r13 (slot 125)) (r30 (slot 625)) ^^^
  det (r02 (slot 1)) (r30 (slot 5)) (r44 (slot 25)) (r13 (slot 125)) (r21 (slot 625)) ^^^
  det (r13 (slot 1)) (r02 (slot 5)) (r21 (slot 25)) (r44 (slot 125)) (r30 (slot 625)) ^^^
  det (r13 (slot 1)) (r02 (slot 5)) (r30 (slot 25)) (r21 (slot 125)) (r44 (slot 625)) ^^^
  det (r13 (slot 1)) (r02 (slot 5)) (r44 (slot 25)) (r21 (slot 125)) (r30 (slot 625))

def batch12 :=
  det (r21 (slot 1)) (r02 (slot 5)) (r30 (slot 25)) (r13 (slot 125)) (r44 (slot 625)) ^^^
  det (r21 (slot 1)) (r02 (slot 5)) (r30 (slot 25)) (r44 (slot 125)) (r13 (slot 625)) ^^^
  det (r21 (slot 1)) (r13 (slot 5)) (r02 (slot 25)) (r44 (slot 125)) (r30 (slot 625)) ^^^
  det (r21 (slot 1)) (r30 (slot 5)) (r02 (slot 25)) (r13 (slot 125)) (r44 (slot 625)) ^^^
  det (r21 (slot 1)) (r44 (slot 5)) (r02 (slot 25)) (r30 (slot 125)) (r13 (slot 625)) ^^^
  det (r13 (slot 1)) (r21 (slot 5)) (r30 (slot 25)) (r02 (slot 125)) (r44 (slot 625)) ^^^
  det (r13 (slot 1)) (r30 (slot 5)) (r21 (slot 25)) (r02 (slot 125)) (r44 (slot 625)) ^^^
  det (r21 (slot 1)) (r13 (slot 5)) (r30 (slot 25)) (r02 (slot 125)) (r44 (slot 625)) ^^^
  det (r21 (slot 1)) (r13 (slot 5)) (r44 (slot 25)) (r02 (slot 125)) (r30 (slot 625)) ^^^
  det (r21 (slot 1)) (r30 (slot 5)) (r44 (slot 25)) (r02 (slot 125)) (r13 (slot 625))

def batch13 :=
  det (r13 (slot 1)) (r21 (slot 5)) (r30 (slot 25)) (r44 (slot 125)) (r02 (slot 625)) ^^^
  det (r13 (slot 1)) (r44 (slot 5)) (r21 (slot 25)) (r30 (slot 125)) (r02 (slot 625)) ^^^
  det (r13 (slot 1)) (r30 (slot 5)) (r44 (slot 25)) (r21 (slot 125)) (r02 (slot 625))

theorem secondOrbit : (((batch0 ^^^ (batch1 ^^^ batch2)) ^^^ ((batch3 ^^^ batch4) ^^^ (batch5 ^^^ batch6))) ^^^ ((batch7 ^^^ (batch8 ^^^ batch9)) ^^^ ((batch10 ^^^ batch11) ^^^ (batch12 ^^^ batch13)))) = target := by decide +kernel

end Companion
end GraphMatroidFrontier
