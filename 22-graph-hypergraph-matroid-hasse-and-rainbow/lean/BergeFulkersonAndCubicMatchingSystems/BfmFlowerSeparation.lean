import BergeFulkersonAndCubicMatchingSystems.BfmFlowerTemplate
import BergeFulkersonAndCubicMatchingSystems.BfmFlowerObstruction
import BergeFulkersonAndCubicMatchingSystems.BfmFlowerClaw
import BergeFulkersonAndCubicMatchingSystems.BfmFlowerContract
import BergeFulkersonAndCubicMatchingSystems.BfmFlowerLift
import BergeFulkersonAndCubicMatchingSystems.BfmOrientedPetersen

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm.Flower

/-! All odd flower graphs carry the oriented cover. Fully replacing
their vertices by triangles keeps the exact matching cover, but excludes
every oriented solution. The same obstruction applies to Petersen. -/

def expanded (k : Nat) := Tri.inflate (flower k)

theorem expandedOrder (k : Nat) :
    Fintype.card (Tri.Point (Vertex k)) = (2*k+3) * 12 := by
  rw [Fintype.card_prod, vertexCount, Fintype.card_fin, Nat.mul_assoc]

theorem expandedEdges (k : Nat) :
    Fintype.card (Tri.Line (Vertex k) (Edge k)) = (2*k+3) * 18 := by
  rw [Fintype.card_sum, expandedOrder, edgeCount, ← Nat.mul_add]

theorem expandedNoDirected (k : Nat) :
    ¬ Directed (expanded k).star (expanded k).left :=
  fun h => noDisorderedFlower k (Tri.projectDirected (flower k) h)

theorem expandedBF (k : Nat) : BF (expanded k).star :=
  Tri.liftBF (flower k) (flowerBF k)

theorem expandedSeparation (k : Nat) :
    Maz.Simple (expanded k) ∧ Maz.Bridgeless (expanded k) ∧ Tri.ClawFree (expanded k) ∧
    BF (expanded k).star ∧ Five (expanded k).star ∧ FR (expanded k).star ∧
    ¬ Directed (expanded k).star (expanded k).left :=
  ⟨Tri.simple _, Tri.bridgeless _ (flowerBridgeless k), Tri.clawFree _,
    expandedBF k, bfFive (expandedBF k), bfFR (expandedBF k), expandedNoDirected k⟩

theorem expandedUnbounded (n : Nat) :
    ∃ k, n < Fintype.card (Tri.Point (Vertex k)) ∧
      ¬ Directed (expanded k).star (expanded k).left := by
  refine ⟨n, ?_, expandedNoDirected n⟩
  rw [expandedOrder]
  omega

def p30 := Tri.inflate Maz.petersen

theorem p30NoDirected : ¬ Directed p30.star p30.left := by
  intro h
  obtain ⟨D,hv,he,hi⟩ := Tri.projectDirected Maz.petersen h
  exact noDirectedPetersen ⟨D,hv,he,fun v _ => hi v⟩

theorem ordinaryPetersen : BF Maz.ps := by
  refine ⟨fun j e => Maz.pTable j e == 1, ?_, ?_⟩
  · unfold Perfect One
    decide +kernel
  · unfold Twice
    decide +kernel

theorem p30Separation :
    Maz.Simple p30 ∧ Maz.Bridgeless p30 ∧ Tri.ClawFree p30 ∧
    BF p30.star ∧ ¬ Directed p30.star p30.left :=
  ⟨Tri.simple _, Tri.bridgeless _ Maz.petersen_bridgeless, Tri.clawFree _,
    Tri.liftBF Maz.petersen ordinaryPetersen, p30NoDirected⟩

end Bfm.Flower
