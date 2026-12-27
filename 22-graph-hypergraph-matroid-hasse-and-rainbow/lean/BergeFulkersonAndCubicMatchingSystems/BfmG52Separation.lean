import BergeFulkersonAndCubicMatchingSystems.BfmG52Negative
import BergeFulkersonAndCubicMatchingSystems.BfmTriangleLocal
import BergeFulkersonAndCubicMatchingSystems.BfmG52Cuts

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm

namespace G52

/-- Bit e of a row selects the e-th edge in lexicographic order. -/
def missing : Fin 6 → Nat := ![0x2c191449230980c1a4c1, 0x98461a60c8913185121, 0x11128694c2306a24460a, 0x6a1892888c614912832, 0x324432035052a06a188c, 0x6a485035244d068354]

def increasing : Fin 6 → Nat := ![0x1266aa8010a25818022c, 0x102008193354a80226ca, 0x2a89514228060552b931, 0x20567485440081649504, 0xd98857c85a956854051, 0x5010222ca5922a94882]

def fourRows : Fin 4 → Nat := ![0x4a861b130c4406a18c1, 0x912868254891d06860a, 0x31118854c23062246134, 0x324432088946849128d4]

def bit (k : Nat) (e : Fin 78) : Bool := (k >>> e.val) % 2 == 1

def directions (i : Fin 6) (e : Fin 78) : Flower.Dir :=
  if bit (missing i) e then .z else if bit (increasing i) e then .f else .r

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem oriented : Flower.Directed star tail := by
  refine ⟨directions, ?_, ?_⟩ <;> decide +kernel

theorem bf : BF star := Flower.directedBF oriented

theorem four : Cover 4 star := by
  refine ⟨fun i => bit (fourRows i), ?_, ?_⟩
  · unfold Perfect One
    decide +kernel
  · decide +kernel

theorem separation :
    Maz.Simple graph ∧ Maz.Bridgeless graph ∧ BF graph.star ∧
    Five graph.star ∧ FR graph.star ∧ Cover 4 graph.star ∧
    Flower.Directed graph.star graph.left ∧ ¬ Petersen graph.star :=
  ⟨simple, bridgeless, bf, bfFive bf, bfFR bf, four, oriented, noPetersen⟩

end G52

end Bfm
