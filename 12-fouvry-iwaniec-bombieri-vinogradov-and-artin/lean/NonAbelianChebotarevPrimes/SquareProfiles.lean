
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NonAbelianChebotarevPrimes.SquareProfiles

def squareIndex (quaternion : Bool) (i : Nat) : Nat :=
  if i < 2 then 0 else if quaternion || decide (i < 4) then 1 else 0

def degreeTwo (i : Nat) : Int :=
  if i = 0 then 2 else if i = 1 then -2 else 0

def traceSum (q : Bool) : Int :=
  ((List.range 8).map (fun i => degreeTwo (squareIndex q i))).sum

def roots (q : Bool) (i : Nat) : Nat :=
  ((List.range 8).filter (fun j => squareIndex q j == i)).length

def fourLinear (i : Nat) : Int :=
  if i < 2 then 4 else 0

def profile (q : Bool) (i : Nat) : Int :=
  fourLinear i + (traceSum q / 8) * degreeTwo i

theorem opposite : traceSum true = -8 ∧ traceSum false = 8 := by
  decide +kernel

theorem identityAndCentre :
    profile true 0 = 2 ∧ profile false 0 = 6 ∧
    profile true 1 = 6 ∧ profile false 1 = 2 := by
  decide +kernel

theorem fullCounting (q : Bool) (i : Nat) (hi : i < 8) :
    profile q i = Int.ofNat (roots q i) := by
  have h : ∀ b : Bool, ∀ j : Fin 8, profile b j.val = Int.ofNat (roots b j.val) := by
    decide +kernel
  exact h q ⟨i,hi⟩

end NonAbelianChebotarevPrimes.SquareProfiles
