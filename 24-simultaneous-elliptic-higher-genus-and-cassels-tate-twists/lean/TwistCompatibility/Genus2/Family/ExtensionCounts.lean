import TwistCompatibility.Genus2.Family.ExtensionElimination

namespace TwistCompatibility.Genus2.Curves.Extension

set_option maxRecDepth 16384
set_option maxHeartbeats 30000000

theorem triple_count :
    tally 24 tripleFamily = 48 := by decide +kernel

theorem g_count : tally 20 gFamily = 8 := by decide +kernel

theorem f_count : tally 20 fFamily = 16 := by decide +kernel

def smallProfile (l : List Nat) : Nat × Nat × Nat × Nat × Bool :=
  (l.length,l.count 2,l.count 4,l.count 6,l.all (· ≥ 2))

theorem h_count :
    smallProfile (fast 20 hFamily) = (512,330,180,2,true) := by decide +kernel

theorem d_count :
    smallProfile (fast 20 dFamily) = (512,348,130,32,true) := by decide +kernel

theorem input_sizes :
    check 20 gFamily = true ∧ check 20 fFamily = true ∧ check 24 tripleFamily = true ∧
    check 20 hFamily = true ∧ check 20 dFamily = true ∧
    (systems gFamily).length = 128 ∧ (systems fFamily).length = 256 ∧
    (systems tripleFamily).length = 1024 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

end TwistCompatibility.Genus2.Curves.Extension
