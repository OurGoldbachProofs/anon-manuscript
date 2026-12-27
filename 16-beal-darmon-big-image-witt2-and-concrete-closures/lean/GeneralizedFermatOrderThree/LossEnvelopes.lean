import GeneralizedFermatOrderThree.LocalJets

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GeneralizedFermatOrderThree

def gx : ℚ := 10729/100000
def gc : ℚ := 10009/100000
def db : ℚ := 12199/100000
def dc : ℚ := 5112/100000
def avgOne : ℚ := 677973/2600000

/-- Columns 0,1,2,3,4 denote absence, exact low orders, and order at least four. -/
def five (a b c d e : ℚ) : Fin 5 → ℚ
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e

/-- Place indices zero, one and two mean at least five, two and three. -/
def xMeasured : Fin 3 → Fin 5 → ℚ
  | 0 => five 0 (gx+1/6) (2*gx+1/12-1162675/10000000) (3*(gx-gc)) 0
  | 1 => five 0 (gx+1/3) (2*gx) (3*gx-1/6) (4*gx-1/6-1162675/10000000)
  | 2 => five (5/36) (gx+11/36) (2*gx+7/36-1/16) (5/36) (5/36)

def xOther : Fin 3 → Fin 5 → ℚ
  | 0 => five 0 (3/8) (1/4) (1/8) 0
  | 1 => five 0 (13/24) (1/6) (7/24) (1/6)
  | 2 => five (5/36) (37/72) (7/18) (5/36) (5/36)

def dOmitted : Fin 3 → Fin 5 → ℚ
  | 0 => five 0 (10/39) (5/39) 0 0
  | 1 => five 0 (1/39) (-1/3) (-4/13) (-4/13)
  | 2 => five (7/78) (9/26) (17/78) (7/78) (7/78)

def dShort : Fin 3 → Fin 5 → ℚ
  | 0 => five 0 (db+1561/10000) (2*db-72/1000) (663/10000) 0
  | 1 => five 0 (db-1/26) (2*db-5/26) (-2383/10000) (-3065/10000)
  | 2 => five (7/78) (db+16/39-1/6) (2*db+27/78-1/3)
      (3*db+7/78-1/2) (4*db+7/78-1/2)

def dLong : Fin 3 → Fin 5 → ℚ
  | 0 => five 0 (dc+5/26) (2*dc) (273/10000) 0
  | 1 => five 0 (dc-1/26) (2*dc-5/26) (-3081/10000) (-3097/10000)
  | 2 => five (7/78) (dc+11/39) (2*dc+7/78) (3*dc-4/39) (4*dc-6/39)

def xFee (p : Fin 3) : ℚ := if p = 0 then 0 else if p = 1 then 1/6 else 5/36
def dFee (p : Fin 3) : ℚ := if p = 0 then 0 else if p = 1 then -19/100 else 7/78
def deficit : Fin 5 → ℚ := five 0 1 (2/3) (1/3) 0
def cubicDeficit : Fin 5 → ℚ := five 0 1 (2/3) 0 0

set_option maxHeartbeats 1800000 in
theorem xCompression :
    ∀ (p : Fin 3) (j : Fin 5),
    xMeasured p j ≤ xFee p + 3/8 * deficit j ∧
    xOther p j ≤ xFee p + 3/8 * deficit j ∧
    xMeasured p j - (gx-gc)*j.val ≤ xFee p + 3/8 * cubicDeficit j := by
  decide +kernel

set_option maxHeartbeats 1800000 in
theorem dCompression :
    ∀ (p : Fin 3) (j : Fin 5), (p = 1 → j ≠ 0) →
    dOmitted p j ≤ dFee p + avgOne*cubicDeficit j ∧
    (dShort p j+dLong p j)/2 ≤ dFee p + avgOne*deficit j := by
  decide +kernel

theorem badLowOrderTransfer :
    xOther 0 1 > xOther 0 3 ∧ dShort 2 1 > 7/78 ∧
    dShort 1 1 > 0 ∧ dShort 1 3 < 0 := by decide +kernel

theorem thirdOrderWall :
    db+dc > 1/6 ∧ 9989/100000 + 4202/100000 < (1/6 : ℚ) ∧
    gc > 1/12 ∧ gc < 1/12 + (1/8)/3 := by decide +kernel

#print axioms xCompression
#print axioms dCompression
#print axioms badLowOrderTransfer
#print axioms thirdOrderWall

end GeneralizedFermatOrderThree
