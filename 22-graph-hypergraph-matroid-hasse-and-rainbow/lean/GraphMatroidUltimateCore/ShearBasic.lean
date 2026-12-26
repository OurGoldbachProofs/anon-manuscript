import GraphMatroidUltimateCore.FlatBasic
import GraphMatroidUltimateCore.ShearKeys

namespace GraphMatroidUltimate
open GraphMatroidFrontier Function
noncomputable section

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

theorem shearStandard (hp : 5 ≤ p) (f : FlatMap p) (hf : spreadPattern (pattern f))
    (i j : CubeKey K) (hg : shearFlag i j) (hi : flatStable f i) (hj : flatStable f j) :
    i = shearT i.b.1 i.m i.u i.w ∧
    j = shearL j.a.2 j.b.1 j.b.2 j.l j.m j.u j.w ∧
    i.b.1 ≠ 0 ∧ 1+i.b.1 ≠ 0 ∧
    j.l = (1+i.m)*j.a.2 ∧ i.b.1*(j.l+j.b.2) = i.m*j.b.2 := by
  have hc := flatRowEq hp hf (flatStableJoin hp hi hj) (flatStableJoin hp hj hi)
    (add_comm i.h j.h) (shearRowComm i j hg)
  obtain ⟨ht,hl,hr,he⟩ := shearConditions i j hg hc
  have hn : i ≠ cubeId K := by
    intro e
    have h := congrArg Prod.fst hg.2.1
    rw [e] at h
    exact zero_ne_one h
  have hb : i.b = (i.b.1,0) := congrArg CubeKey.b ht
  refine ⟨ht,hl,?_,?_,hr,he⟩
  · intro h
    apply hn
    apply flatNoCol hp f hf i hi hg.1
    rw [hb,h]
    rfl
  · intro h
    apply hn
    apply flatNoSym hp f hf i hi hg.1
    rw [hb,hg.2.1]
    exact Prod.ext h (zero_add _)

end
end GraphMatroidUltimate
