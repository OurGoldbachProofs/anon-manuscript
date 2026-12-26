import PoissonMaster.MultiJump.SoHalf
import PoissonMaster.MultiJump.StateTest0
import PoissonMaster.MultiJump.StateTest1
import PoissonMaster.MultiJump.StateTest2
import PoissonMaster.MultiJump.StateTest3
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 120000000
set_option maxRecDepth 60000
namespace PoissonMaster.MultiJump.Events.Sep

def masses : Vec :=
  let f := prod [1,-1] (([100,62,36,26,26,13]:Vec).map (·/100))
  var ++ [height (prod f f) 0]
def unsigned (k : ℕ) : ℚ :=
  (masses.zipIdx.map fun (v,i) =>
    let n := k/16^i%16
    if n%2 = 1 then 0 else
      ([1,1,3,15,105,945]:Vec)[n/2]! * v^(n/2)).prod

def known (lab m : ℕ) : Bool :=
  let a := entry table0 m
  let b := entry table1 m
  let c := entry table2 m
  let d := entry table3 m
  decide (((a+b+c+d:ℤ):ℚ) = 2*(common:ℚ)*unsigned lab) &&
    (large lab || a-b+c-d == 0) &&
    (lab != 0 || (c+d)*10^8 == 2*common*2679672)

theorem consistency :
    (labels.zip digits).all (fun (n,m) => known n m) = true ∧
    masses[7]! = 166088623/1247400000 := by decide +kernel

def charged : ℚ :=
  let value : ℤ := ((digits.zip (coeff 0 [soHalf.code])).map fun (m,x) =>
    x*(entry table0 m - entry table1 m + 5*entry table2 m + 3*entry table3 m)).sum
  (value:ℚ)/(4*(common:ℚ)*(scale:ℚ)^2*(unit:ℚ)^2)

def reduced : ℚ :=
  (soHalf.cost + 36782045167127*(unit:ℚ)*2679672/10^8 + 38*10^14)/(unit:ℚ)^2

theorem comparison :
    soHalf.center[45]! = 0 ∧
    12103/100000 < charged ∧ reduced < 11965/100000 ∧
    138/100000 < charged-reduced := by decide +kernel

end PoissonMaster.MultiJump.Events.Sep
