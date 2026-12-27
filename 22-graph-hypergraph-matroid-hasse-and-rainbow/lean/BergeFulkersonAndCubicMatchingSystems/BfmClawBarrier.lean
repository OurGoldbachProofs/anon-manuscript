import BergeFulkersonAndCubicMatchingSystems.BfmFano
import BergeFulkersonAndCubicMatchingSystems.BfmOrientedCycles
import BergeFulkersonAndCubicMatchingSystems.BfmFlowerIndex
import BergeFulkersonAndCubicMatchingSystems.BfmMazEncoding

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm

namespace Flower


/-- Restricting BF to simple claw-free cubic graphs loses no generality. -/
theorem clawEquivalence :
    Maz.Universal Maz.BF ↔
      Maz.UniversalSimple (fun G => Tri.ClawFree G → BF G.star) := by
  constructor
  · intro h X Y _ _ G hb _ _
    exact (Maz.bf_star G).mp (h G hb)
  · classical
    intro h X Y _ _ G hb
    have hu := h (Tri.inflate G) (Tri.bridgeless G hb) (Tri.simple G) (Tri.clawFree G)
    exact (Maz.bf_star G).mpr (Tri.descendBF G hu)

theorem clawFourNecessity
    (h : Maz.UniversalSimple (fun G => Tri.ClawFree G → Cover 4 G.star)) :
    Maz.Universal (fun G => FiveCDC G.star) := by
  classical
  intro X Y _ _ G hb
  exact (Tri.inflationIffCDC G).mp (h _ (Tri.bridgeless G hb) (Tri.simple G) (Tri.clawFree G))

theorem properThree {V E : Type} {g : V → Star E} (h : Tri.Proper3 g) : Three g := by
  obtain ⟨c,hc⟩ := h
  have t : ∀ a b d, Triple a b d → Reorders (a,b,d) (0,1,2) := by
    unfold Triple Reorders
    decide
  exact ⟨c,fun v => t _ _ _ (hc v)⟩

theorem index52 : Cover 4 G52.star ∧ ¬ Cover 3 G52.star :=
  ⟨G52.four,fun h => G52.noThree (properThree (Tri.coverProper h))⟩

theorem double52 : FiveCDC G52.star ∧ SixCDC G52.star := by
  have h := fourToCDC (G := G52.graph) G52.four
  exact ⟨h,fiveToSixCDC h⟩

theorem index156 :
    Cover 4 (Tri.inflate G52.graph).star ∧ ¬ Cover 3 (Tri.inflate G52.graph).star :=
  ⟨Tri.liftCover G52.graph G52.four,fun h =>
    G52.noThree (properThree (Tri.collapse G52.graph (Tri.coverProper h)))⟩

theorem clawFamily (k : Nat) :
    Maz.Simple (expanded k) ∧ Maz.Bridgeless (expanded k) ∧ Tri.ClawFree (expanded k) ∧
    BF (expanded k).star ∧ Cover 4 (expanded k).star ∧ ¬ Cover 3 (expanded k).star ∧
    FiveCDC (expanded k).star ∧ ¬ O6C4C (expanded k).star (expanded k).left := by
  obtain ⟨hs,hb,hc,hf,_,_,ho⟩ := expandedSeparation k
  exact ⟨hs,hb,hc,hf,(expandedIndex k).1,(expandedIndex k).2,
    fourToCDC (G := expanded k) (expandedFour k),
    fun h => ho ((orientationIff _ _).mp h)⟩

theorem clawArbitrarilyLarge (n : Nat) :
    ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (_ : DecidableEq X) (G : Maz.Graph X Y),
      n < Fintype.card X ∧ Maz.Simple G ∧ Maz.Bridgeless G ∧ Tri.ClawFree G ∧
      BF G.star ∧ Cover 4 G.star ∧ ¬ Cover 3 G.star ∧ FiveCDC G.star ∧
      ¬ O6C4C G.star G.left := by
  refine ⟨Tri.Point (Vertex n), Tri.Line (Vertex n) (Edge n), inferInstance, inferInstance,
    inferInstance, expanded n, ?_, clawFamily n⟩
  rw [expandedOrder]
  omega

theorem flowerSystems (k : Nat) :
    BF (graph k) ∧ Five (graph k) ∧ FR (graph k) ∧ Cover 4 (graph k) ∧
    FiveCDC (graph k) ∧ O6C4C (graph k) src :=
  ⟨flowerBF k,flowerFive k,flowerFR k,flowerFour k,
    fourToCDC (G := flower k) (flowerFour k),(orientationIff _ _).mpr (orientedFlower k)⟩

end Flower

end Bfm
