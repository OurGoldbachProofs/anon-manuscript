import TwistCompatibility.Elliptic.Sharp

namespace TwistCompatibility.Elliptic.Descent

structure Trial where
  d : Int
  l : Nat
  z : List Nat
  values : List Nat

/-- Trial indexed by the omitted member of the ordered four-tuple. -/
def trialsFour : List Trial :=
  [⟨47,3,[1,0,3,1],[2,1,1,0]⟩,
   ⟨-127,4,[1,0,1,1],[1,2,0,0]⟩,
   ⟨29,2,[0,1,0,7],[1,0,2,1]⟩,
   ⟨43,1,[0,1,1,2],[1,0,1,2]⟩]

def trialScores (t : Trial) :=
  examples.zipWith (fun c z => score c t.l z) t.z

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem trial_check : trialsFour.all (fun t => trialScores t == t.values) = true := by
  decide +kernel

theorem trial_small : (List.range 4).all (fun i => trialsFour.any (fun t =>
    (t.values.eraseIdx i).all (· ≤ 1))) = true := by
  decide +kernel

end TwistCompatibility.Elliptic.Descent
