import Poisson.Gaussian
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
namespace Poisson.WallShared

def shape : Gaussian.Row := [1,76/100,-71/100,42/100]
def h : ℚ := 1285613/10^6
def fee : ℚ := (13087453365763-40881080398-373961063760+719387058039)/10^15

def test (x : ℚ) : Bool :=
  let B := 2*x/(1+2*x)
  let b := B-1/10^10
  let p : ℚ := 16/25
  let g := Gaussian.G p shape 0 []
  let u := Gaussian.U p (4/5) 1 shape 0 []
  decide (0 < b ∧ (2-1/x)*B < h*b ∧ B < (1+1/10^6)*b ∧
    b*(u-fee)-g < -(17/10^6:ℚ))

theorem common (x y u v b B : ℝ) (hx : B < b*(x+u))
    (hy : B < b*(y+v)) : 2*B < b*(x+y+u+v) := by linarith

theorem budget :
    (51/50:ℚ)*(13087516855/10^12) < fee ∧
    (6999/5000:ℚ) < 1399801/10^6 ∧
    (8/300:ℚ)*(9/8) = 9/300 ∧
    test (6999/5000) = true ∧ test (1399801/10^6) = true := by decide +kernel

#print axioms common
#print axioms budget

/-- Descending by i+j, then by i.  The scale of the high widths is 10^15. -/
def pairs (a : ℚ) (stop N : ℕ) : List (ℕ × ℕ) :=
  (List.range (2*stop)).reverse.flatMap fun (n : ℕ) =>
    if (n:ℚ)/N-a-1/10^6 > 15/1000 then
      (List.range stop).reverse.filterMap fun (i : ℕ) =>
        if i < n ∧ 8 ≤ n-i ∧ n-i < i then some (i,n-i) else none
    else []

def bands (h : ℚ) (stop cnt lower : ℕ) : Bool :=
  let a := h-1
  let N : ℕ := if 5/4 < h then 125 else 100
  let ps := pairs a stop N
  let step := fun (s : ℚ × ℚ × Bool) (ij : ℕ × ℕ) =>
    let i : ℚ := ij.1
    let j : ℚ := ij.2
    let z := (i+j)/N-1/10^6
    let w := 6*z*10^15/(100*(i+1)*(j+1))
    let R := min s.1 (z-a)
    let L := R - ((w.num.natAbs / w.den : ℕ) : ℚ)/10^15
    (L, s.2.1 + 1/((i+1)*(j+1)), s.2.2 && decide
      (8 ≤ j ∧ j < i ∧ (i+1)/N ≤ a ∧
       0 < L ∧ L < R ∧ R < 1/3 ∧ 1-R+(i+j)/N > h ∧
       1-R+j/N > 1+1/10^6 ∧ 3*(1-R)>2*(1+1/10^6) ∧
       (i+j+2)/N ≤ 1-R))
  let res := ps.foldl step (1/3,0,true)
  res.2.2 && decide (cnt = ps.length ∧ stop < cnt ∧
    7/500 < (lower:ℚ)/1000 ∧ (lower:ℚ)/1000 < res.2.1)

def hostile (x h : ℚ) (g u f l r : ℕ) : Bool :=
  let B := 2*x/(1+2*x)
  let b := B-1/10^10
  let fee := (f:ℚ)-l+r
  decide (0 < b ∧ (2-1/x)*B < h*b ∧ B < (1+1/10^6)*b ∧
    (u:ℚ) > fee ∧ b*(u-fee)-g < -(8*10^9:ℚ))

theorem placement :
    (1398/1000:ℚ) < 139801/100000 ∧
    (131523/100000:ℚ) < 32881/25000 ∧
    bands (179602139801/139801000000) 35 230 424 = true ∧
    bands (40762032881/32881000000) 23 80 297 = true := by decide +kernel

theorem evenSmall : hostile (139801/100000) (179602139801/139801000000) 698390606257849 952966546519619 4792348016667 57257835619 111722241532 = true := by decide +kernel

theorem evenLarge : hostile (139801/100000) (179602139801/139801000000) 1151428568266336 1571130066127044 7855018479628 93267975491 176474086667 = true := by decide +kernel

theorem evenFourth : hostile (139801/100000) (179602139801/139801000000) 1855980915339717 2532400126443502 12514308131210 145985750219 273341218002 = true := by decide +kernel

theorem dualSmall : hostile (32881/25000) (40762032881/32881000000) 689440490778343 957827519590380 6285846247673 32274891361 56409813204 = true := by decide +kernel

theorem dualLarge : hostile (32881/25000) (40762032881/32881000000) 927439932346137 1288457060849213 8424317700724 43715083892 74407385733 = true := by decide +kernel

theorem dualFourth : hostile (32881/25000) (40762032881/32881000000) 1178386346562305 1637091453275313 10706263546238 55880873472 94871417082 = true := by decide +kernel

#print axioms placement
#print axioms evenSmall
#print axioms evenLarge
#print axioms dualSmall
#print axioms dualLarge
#print axioms evenFourth
#print axioms dualFourth
end Poisson.WallShared
