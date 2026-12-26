import Init
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

namespace NumberFieldTwoTorsionV6.PrimeChecks

/-- Exhaust division in consecutive blocks, so that the recursion depth
is bounded by the sum of the two loop lengths. -/
def segment (p a : Nat) : Nat → Bool
  | 0 => true
  | k+1 => p % (a+k) != 0 && segment p a k

def segments (p : Nat) : Nat → Bool
  | 0 => true
  | k+1 => segment p (2+150*k) 150 && segments p k

theorem largest :
    22501^2 > 501837913 ∧ segments 501837913 150 = true := by decide +kernel

def shortTrial (p : Nat) : Bool :=
  ((List.range 36).all fun k => p ≤ (2+k) || p % (2+k) != 0)

theorem smaller :
    ∀ p ∈ [3,5,11,23,31,59,71,83,103,263,271,419,569,863,1279],
      2 < p ∧ p < 37^2 ∧ shortTrial p = true := by decide +kernel

theorem distinct_roots :
    ((-4 : Int)-5*11) % 59 = 0 ∧ ((-4 : Int)+5*11) % 59 ≠ 0 ∧
    ((-13 : Int)-6*15) % 103 = 0 ∧ ((-9 : Int)-8*15) % 103 ≠ 0 := by decide +kernel

end NumberFieldTwoTorsionV6.PrimeChecks
