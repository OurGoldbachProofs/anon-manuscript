import TwistCompatibility.Elliptic.Descent

namespace TwistCompatibility.Elliptic.Descent
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

def examples := [first,second,third,fourth]

theorem factorization :
    first.H = 2^4 ∧ first.K = 2 ∧ first.H-first.K = 2*7 ∧
    second.H = -(2^6) ∧ second.K = -2 ∧ second.H-second.K = -(2*31) ∧
    third.H = 2*5*13 ∧ third.K = 5 ∧ third.H-third.K = 5^3 ∧
    fourth.H = 2^2*3*11^2*19 ∧ fourth.K = 2*3^2*11*19 ∧
      fourth.H-fourth.K = 2*3*11*19^2 := by decide +kernel

theorem localDimensions : examples.all valid = true := by decide +kernel

theorem exactMinima : examples.map (fun c => labels.map (minimum c)) =
    [[2,0,0,2,1,0,0,2],[2,0,0,1,2,0,0,2],[1,1,2,0,0,2,1,1],[1,2,1,0,0,1,2,1]] := by
  decide +kernel

theorem masks : examples.map mask = [118,110,219,189] := by decide +kernel

def hits (c : Curve) (l : Nat) := (choices c).any (fun z => score c l z ≤ 1)

theorem four_fail : labels.any (fun l => examples.all (fun c => hits c l)) = false := by
  decide +kernel

theorem any_three : (List.range 4).all (fun i =>
    labels.any fun l => (examples.eraseIdx i).all (fun c => hits c l)) = true := by
  decide +kernel

end TwistCompatibility.Elliptic.Descent
