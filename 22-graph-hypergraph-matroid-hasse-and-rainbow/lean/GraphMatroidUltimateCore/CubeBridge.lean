import GraphMatroidUltimateCore.CubeLines
import GraphMatroidUltimateCore.PlanePotential

namespace GraphMatroidUltimate
open GraphMatroidFrontier
noncomputable section

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

abbrev FlatMap (p : ℕ) [Fact p.Prime] := MapSet (factor (0 : ZMod p) 0)

def spreadPattern (s : Pattern K) : Prop :=
  ∀ d : V K, d ≠ 0 →
    (∃ x y z, s x y ∧ s x z ∧ dot d y ≠ dot d z) ∧
    (∃ y x z, s x y ∧ s z y ∧ dot d x ≠ dot d z) ∧
    (∃ z x y, s x (z-x) ∧ s y (z-y) ∧ dot d x ≠ dot d y)

def flatStable (f : FlatMap p) (i : CubeKey K) : Prop :=
  ∀ x, f.val (cubeRow 0 i x) = cubeCol 0 i (f.val x)

def translationFlag (i j : CubeKey K) : Prop :=
  i.h = 0 ∧ i.a = (1,0) ∧ j.h = 0 ∧ j.a = (0,1)

def shearFlag (i j : CubeKey K) : Prop :=
  i.h = 0 ∧ i.a = (1,0) ∧ j.h = 1 ∧ j.a.1 = 0

abbrev FlatRecord (p : ℕ) [Fact p.Prime] :=
  CubeKey (ZMod p) × CubeKey (ZMod p) × FlatMap p

def flatCount (P : CubeKey K → CubeKey K → Prop) : ℕ :=
  Nat.card {t : FlatRecord p // P t.1 t.2.1 ∧ flatStable t.2.2 t.1 ∧
    flatStable t.2.2 t.2.1 ∧ spreadPattern (pattern t.2.2)}

def flatGoodCount (p : ℕ) [Fact p.Prime] : ℕ :=
  Nat.card {f : FlatMap p // spreadPattern (pattern f)}

end
end GraphMatroidUltimate
