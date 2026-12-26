import GraphMatroidFrontierCore.OddOrder
namespace GraphMatroidUltimate
open GraphMatroidFrontier
noncomputable section

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

def cubeStep (v h l m u : K) (a : V K) (x : Point K) : Point K :=
  (loc h a x.1,x.2+(h*x.1.2^2/2+l*x.1.1+m*x.1.2+u+v*spill x.1.2 a.2))

def CubeGood (v : K) (f : MapSet (factor 0 v)) : Prop :=
  ¬p^8 ∣ Nat.card (Fiber (factor 0 v) (pattern f))

end
end GraphMatroidUltimate
