import KaplanskyCharZeroAndTorsionFreeGroupRings.KzdParity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace KaplanskyCharZeroAndTorsionFreeGroupRings

def supportG : List P := [
  ⟨(0,0,-1),.e⟩,
  ⟨(0,0,0),.e⟩,
  ⟨(0,1,-1),.e⟩,
  ⟨(0,1,0),.e⟩,
  ⟨(1,0,-1),.e⟩,
  ⟨(1,0,0),.e⟩,
  ⟨(1,1,-1),.e⟩,
  ⟨(1,1,0),.e⟩,
  ⟨(-1,-1,0),.a⟩,
  ⟨(0,-1,1),.a⟩,
  ⟨(0,0,1),.a⟩,
  ⟨(1,0,0),.a⟩,
  ⟨(0,-1,1),.b⟩,
  ⟨(0,0,0),.b⟩,
  ⟨(1,0,0),.b⟩,
  ⟨(1,1,1),.b⟩,
  ⟨(-1,0,-1),.c⟩,
  ⟨(0,-1,-1),.c⟩,
  ⟨(0,0,0),.c⟩,
  ⟨(0,1,-1),.c⟩,
  ⟨(1,0,-1),.c⟩]

def inverseG : List P := [
  ⟨(-1,-1,0),.e⟩,
  ⟨(-1,-1,1),.e⟩,
  ⟨(-1,0,0),.e⟩,
  ⟨(-1,0,1),.e⟩,
  ⟨(0,-1,0),.e⟩,
  ⟨(0,-1,1),.e⟩,
  ⟨(0,0,0),.e⟩,
  ⟨(0,0,1),.e⟩,
  ⟨(-2,-1,0),.a⟩,
  ⟨(-1,-1,1),.a⟩,
  ⟨(-1,0,1),.a⟩,
  ⟨(0,0,0),.a⟩,
  ⟨(0,-2,1),.b⟩,
  ⟨(0,-1,0),.b⟩,
  ⟨(1,-1,0),.b⟩,
  ⟨(1,0,1),.b⟩,
  ⟨(-1,0,0),.c⟩,
  ⟨(0,-1,0),.c⟩,
  ⟨(0,0,-1),.c⟩,
  ⟨(0,1,0),.c⟩,
  ⟨(1,0,0),.c⟩]

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem gardamForward : binarySum supportG * binarySum inverseG = 1 :=
  binarySound _ _ (by decide +kernel)

theorem gardamBackward : binarySum inverseG * binarySum supportG = 1 :=
  binarySound _ _ (by decide +kernel)

end KaplanskyCharZeroAndTorsionFreeGroupRings
