import Std

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ExactOddAsymptotic.Averaging.Ledger

def below (i j k q : Nat) : Prop :=
  let t := 2*(i+j)
  ((i+j)^(i+j) * (k+t)^(k+t))^2 < (i^i*j^j*k^k*t^t)^2*q^k

def above (i j k q : Nat) : Prop :=
  let t := 2*(i+j)
  (i^i*j^j*k^k*t^t)^2*q^k < ((i+j)^(i+j) * (k+t)^(k+t))^2

theorem corners :
    below 65 53 71 1058 ∧ above 65 53 71 1057 ∧
    below 543 365 540 1058 ∧ above 543 365 540 1057 := by
  unfold below above
  decide +kernel

theorem plainSign : below 0 5 3 108 ∧ above 0 5 3 107 := by
  unfold below above
  decide +kernel

theorem mixed : above 345 279 376 961 := by
  unfold above
  decide +kernel

def ceilingAt (a b k : Nat) : Prop :=
  (k-1)*b < a*10^9 ∧ a*10^9 ≤ k*b

theorem basic :
    ceilingAt 56814751139962136050834633230318 (16*10^18*30000^2*10^8) 39455 ∧
    ceilingAt 1803124450408024055941632000000 (16*10^18*30000^2*10^8) 1253 := by
  unfold ceilingAt
  decide +kernel

theorem refined :
    ceilingAt 98764852962236747565811174376255 (16*10^18*60000^2*10^8) 17147 ∧
    ceilingAt 3214938004437675371262048320000 (16*10^18*60000^2*10^8) 559 := by
  unfold ceilingAt
  decide +kernel

theorem areas :
    457*12904320*76780704 - 1831*2970240*76780704 = 919*2970240*12904320 ∧
    919*2970240*236269 = 18380*457*76780704 := by decide +kernel

theorem wallSupport (r : Nat) (hr : 497*r ≤ 2000) : r ≤ 4 := by omega

theorem cornerCorrection (r : Int) (h : 0 ≤ r) (h' : r ≤ 3) :
    12*(if r = 0 then (1 : Int) else 0) =
      8 - 4*(if r % 2 = 0 then -1 else 1)
      - 4*(if r = 0 then 0 else if r = 1 then 1 else if r = 2 then 3 else 7)
      + (if r = 3 then 24 else 0) := by
  have e : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases e with rfl | rfl | rfl | rfl <;> decide

end ExactOddAsymptotic.Averaging.Ledger
