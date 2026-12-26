import Init

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 24000000

namespace EnergyData
abbrev Pol := List Int

def addP : Pol → Pol → Pol
  | [], p => p
  | p, [] => p
  | a::u,b::v => (a+b)::addP u v

def scaleP (a : Int) (u : Pol) : Pol := u.map (a * ·)

def mulP : Pol → Pol → Pol
  | [], _ => []
  | a::u, v => addP (scaleP a v) (0 :: mulP u v)

def powerP (u : Pol) : Nat → Pol
  | 0 => [1]
  | k+1 => mulP u (powerP u k)

-- Coefficients of (c+dT)^deg p * p((a+bT)/(c+dT)).
def chart (u v : Pol) : Pol → Pol
  | [] => []
  | [a] => [a]
  | a::b::p => addP (scaleP a (powerP v (p.length+1))) (mulP u (chart u v (b::p)))

def green (u : Pol) : Bool := match u with
  | [] => false
  | a::p => decide (0 < a) && p.all (fun b => decide (0 ≤ b))

def fac : Nat → Nat
  | 0 => 1
  | k+1 => (k+1)*fac k

-- 12! L_i^(2)(2x)
def basis (i : Nat) : Pol :=
  (List.range (i+1)).map fun j =>
    (-2 : Int)^j * Int.ofNat (fac 12 / fac j * (fac (i+2) / (fac (i-j)*fac (j+2))))

def series (e : Int) : Nat → Pol → Pol
  | _, [] => []
  | i, a::p => addP (scaleP (a * e^i) (basis i)) (series e (i+1) p)

def fractionSeq (a b : Pol) : Nat → Pol
  | 0 => a
  | 1 => b
  | i+2 => addP (mulP [Int.ofNat (2*(i+2)),1] (fractionSeq a b (i+1)))
      (scaleP (-Int.ofNat ((i+2)*(i+1))) (fractionSeq a b i))


def mass : Int := 10^26

def num := fractionSeq [0] [1] 8
def den := fractionSeq [1] [2,1] 8

def below : Pol := (List.range 33).map fun i => Int.ofNat (fac 32 / fac i)
def above : Pol := addP below (List.replicate 32 0 ++ [1])

def core (w : Pol) (dual : Bool) : Pol :=
  let n := if dual then num else [6,6,3,1]
  let d := if dual then den else [0,0,0,0,1]
  let r := if dual then series (-1) 0 w else scaleP (-1) (series 1 0 w)
  addP (scaleP (mass * Int.ofNat (fac 12)) n) (mulP d r)

def weighted (p : Pol) (dual : Bool) (t l h : Int) : Pol :=
  let d := if dual then den else [0,0,0,0,1]
  let a := t*530^5
  let b := if t == 0 then 1 else (100 : Int)^6
  let k := if t == 0 then 0 else 10
  let low := scaleP (2*a*b*l) below
  let high := scaleP (-(a^2*l)) above
  let cost := scaleP (-(b^2*h)) above
  let adj := if t == 0 then cost else
    addP high (List.replicate 5 0 ++ addP low (List.replicate 5 0 ++ cost))
  addP (List.replicate k 0 ++ scaleP (Int.ofNat (fac 32) * b^2) p)
    (scaleP (Int.ofNat (fac 12)) (mulP d adj))

def cover (p : Pol) (a : Int) : Pol → Bool
  | [] => true
  | b :: u => decide (a < b) && green (chart [a,b] [10000,10000] p) && cover p b u

def oddGain (u : Pol) : Int :=
  match u with
  | a :: _ => a
  | [] => 0

def target (w : Pol) (l r h j : Int) : Bool :=
  let k := Int.ofNat (fac 12)
  let q := oddGain (series (-1) 0 w) - oddGain (series 1 0 w)
  decide (15101*6*10^44*4*k*mass <
    1000*314159265358^4*(3*k*mass + 4*q + 4*k*(2*(h+j)-72*(l+r))))

def w0 : Pol := [14453312436386508887293952, -3869050530916395485495296, -221066710043264305594368, 355944752947372549472256, 8339617044388698390528, -44022271410833088053248, -190364669178387234816, 9114864487127509368832, -91656828942420885504, -1785994873887020810240, 37663350118870089728, 456033874120161296384]
theorem value0 : target w0 0 0 306802537053596311093248 0 = true := by decide +kernel
def base0A : Pol := core w0 false
theorem cells0A0 : cover (weighted base0A false 0 0 306802537053596311093248) 0 [40900] = true := by decide +kernel
theorem cells0A1 : cover base0A 40900 [53175, 54709, 55476, 56243, 59312, 65450, 90000, 120000, 150000, 190000, 210000, 230000, 300000, 370000, 450000, 550000] = true := by decide +kernel
theorem end0A : green (chart [55,1] [1,0] base0A) = true := by decide +kernel

def base0B : Pol := core w0 true
theorem cells0B0 : cover base0B 0 [45000, 50625, 53437, 54843, 56250, 67500, 90000, 120000, 150000, 190000, 210000, 230000, 300000, 370000, 450000, 550000] = true := by decide +kernel
theorem end0B : green (chart [55,1] [1,0] base0B) = true := by decide +kernel

def w1 : Pol := [18151126734742952188313600, -3884719216367101913595904, -366299644149764135583744, 362974811775578591461376, 27030761443772602515456, -45115626636932804509696, -3665508686671792046080, 9434745302090759798784, 594813648050542477312, -1857104051713449918464, -114271953261484900352, 477212271614998347776]
theorem value1 : target w1 0 0 0 320772130854364250112000 = true := by decide +kernel
def base1A : Pol := core w1 false
theorem cells1A0 : cover base1A 0 [45000, 50625, 53437, 54843, 56250, 67500, 90000, 105000, 120000, 150000, 190000, 210000, 230000, 300000, 370000, 450000, 550000] = true := by decide +kernel
theorem end1A : green (chart [55,1] [1,0] base1A) = true := by decide +kernel

def base1B : Pol := core w1 true
theorem cells1B0 : cover (weighted base1B true 0 0 320772130854364250112000) 0 [38000] = true := by decide +kernel
theorem cells1B1 : cover base1B 38000 [51000, 54250, 55875, 57500, 64000, 90000, 120000, 150000, 190000, 210000, 230000, 300000, 370000, 450000, 550000] = true := by decide +kernel
theorem end1B : green (chart [55,1] [1,0] base1B) = true := by decide +kernel

def w2 : Pol := [14405910707502502201262080, -4503274087811883693244416, -81691812919095483957248, 318084778640765117005824, -1973569269428937031680, -35985523853154926460928, 799709724744822685696, 7068610284942057799680, -189314363205834440704, -1362669517203720896512, 46458283022046683136, 348759002266457669632]
theorem value2 : target w2 39698287458815769051136 12197517645844150484992 0 0 = true := by decide +kernel
def base2A : Pol := core w2 false
theorem cells2A0 : cover (weighted base2A false 100 39698287458815769051136 0) 40900 [50511, 52914, 55317, 60123] = true := by decide +kernel
theorem cells2A1 : cover (weighted base2A false 73 39698287458815769051136 0) 60123 [65440] = true := by decide +kernel
theorem cells2A2 : cover (weighted base2A false 48 39698287458815769051136 0) 65440 [69530] = true := by decide +kernel
theorem cells2A3 : cover (weighted base2A false 29 39698287458815769051136 0) 69530 [72802] = true := by decide +kernel
theorem cells2A4 : cover base2A 72802 [90000, 120000, 150000, 190000, 210000, 230000, 300000, 370000, 450000, 550000] = true := by decide +kernel
theorem end2A : green (chart [55,1] [1,0] base2A) = true := by decide +kernel

def base2B : Pol := core w2 true
theorem cells2B0 : cover (weighted base2B true 100 12197517645844150484992 0) 38000 [46930, 51395, 53627, 55860] = true := by decide +kernel
theorem cells2B1 : cover (weighted base2B true 73 12197517645844150484992 0) 55860 [60800] = true := by decide +kernel
theorem cells2B2 : cover (weighted base2B true 48 12197517645844150484992 0) 60800 [64600] = true := by decide +kernel
theorem cells2B3 : cover (weighted base2B true 29 12197517645844150484992 0) 64600 [67640] = true := by decide +kernel
theorem cells2B4 : cover base2B 67640 [90000, 120000, 150000, 190000, 230000, 300000, 370000, 450000, 550000] = true := by decide +kernel
theorem end2B : green (chart [55,1] [1,0] base2B) = true := by decide +kernel


end EnergyData

#print axioms EnergyData.value0
#print axioms EnergyData.cells0A0
#print axioms EnergyData.cells0A1
#print axioms EnergyData.end0A
#print axioms EnergyData.cells0B0
#print axioms EnergyData.end0B
#print axioms EnergyData.value1
#print axioms EnergyData.cells1A0
#print axioms EnergyData.end1A
#print axioms EnergyData.cells1B0
#print axioms EnergyData.cells1B1
#print axioms EnergyData.end1B
#print axioms EnergyData.value2
#print axioms EnergyData.cells2A0
#print axioms EnergyData.cells2A1
#print axioms EnergyData.cells2A2
#print axioms EnergyData.cells2A3
#print axioms EnergyData.cells2A4
#print axioms EnergyData.end2A
#print axioms EnergyData.cells2B0
#print axioms EnergyData.cells2B1
#print axioms EnergyData.cells2B2
#print axioms EnergyData.cells2B3
#print axioms EnergyData.cells2B4
#print axioms EnergyData.end2B
