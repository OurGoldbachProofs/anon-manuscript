import Init
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 24000000

namespace ColourChart

abbrev Pol := List Int
def addP : Pol → Pol → Pol
  | [], p => p
  | p, [] => p
  | a::u, b::v => (a+b) :: addP u v

def scaleP (a : Int) (u : Pol) : Pol := u.map (a * ·)

def mulP : Pol → Pol → Pol
  | [], _ => []
  | a::u, v => addP (scaleP a v) (0 :: mulP u v)

def lin (a b : Int) (u : Pol) : Pol := addP (scaleP a u) (0 :: scaleP b u)

-- Homogeneous Horner recursion, retaining the denominator at every step.
def twist (a b c d : Int) : Pol → Pol × Pol
  | [] => ([],[1])
  | e::p =>
    let z := twist a b c d p
    (addP (scaleP e z.2) (lin a b z.1), lin c d z.2)

def green (p : Pol) : Bool := p.all fun b => decide (0 ≤ b)
def cover (p : Pol) (a : Int) : Pol → Bool
  | [] => true
  | b::u => decide (a < b) && green (twist a b 10000 10000 p).1 && cover p b u

def endpoint (a : Int) : Pol → Int
  | [] => a
  | b::u => endpoint b u

def fac : Nat → Nat
  | 0 => 1
  | k+1 => (k+1)*fac k

def basis (i : Nat) : Pol :=
  (List.range (i+1)).map fun j =>
    (-2 : Int)^j * Int.ofNat (fac 16 / fac j * (fac (i+2) / (fac (i-j)*fac (j+2))))

def series (e : Int) : Nat → Pol → Pol
  | _, [] => []
  | i, a::p => addP (scaleP (a * e^i) (basis i)) (series e (i+1) p)

def convergent (x y : Pol) : Nat → Pol
  | 0 => x
  | 1 => y
  | i+2 => addP (mulP [Int.ofNat (2*(i+2)),1] (convergent x y (i+1)))
      (scaleP (-Int.ofNat ((i+2)*(i+1))) (convergent x y i))

def mass : Int := 10^26
def denom (dual : Bool) := if dual then convergent [1] [2,1] 8 else [0,0,0,0,1]
def low : Pol := (List.range 33).map fun i => Int.ofNat (fac 32 / fac i)
def high : Pol := addP low (List.replicate 32 0 ++ [1])

def core (w : Pol) (dual : Bool) : Pol :=
  let n := if dual then convergent [0] [1] 8 else [6,6,3,1]
  let r := if dual then series (-1) 0 w else scaleP (-1) (series 1 0 w)
  addP (scaleP (mass * Int.ofNat (fac 16)) n) (mulP (denom dual) r)

-- v stores the linear weights, g the diagonal evaluation of the harmonic blocks.
def evalP (p : Pol) : Pol → Pol
  | [] => []
  | [a] => [a]
  | a::b::v => addP [a] (mulP p (evalP p (b::v)))

def liftPoly (m : Int) : Pol → Nat → Pol
  | [], _ => []
  | a::v, n => (a*m^n) :: liftPoly m v (n-1)

def short (m fee : Int) (v g : Pol) : Pol :=
  let t := [-2*m,200]
  let h := mulP [2*m,-100] (mulP [2*m,-100] [3*m,-100])
  let y := 200*m^5
  let u := scaleP (72*y) (mulP h (evalP t (liftPoly m v 3)))
  let w := mulP (mulP h h) (evalP t (liftPoly m g 6))
  addP (0::u) (addP (scaleP (-1) w) [0,0,-36*y*y*fee])

def patch (p : Pol) (dual hi : Bool) (m fee : Int) (v g : Pol) : Pol :=
  let k := Int.ofNat (fac 16)
  let d := denom dual
  let u := 36*(200*m^5)^2
  let z := mulP d (short m fee v g)
  let c := 0::0::scaleP (u*mass) d
  if m == 0 then addP (scaleP (Int.ofNat (fac 32)) p) (scaleP (-k*fee) (mulP d high))
  else if hi then scaleP k (addP z c)
  else addP (0::0::scaleP (Int.ofNat (fac 32)*u) p)
    (scaleP k (addP (mulP low z) (scaleP (-1) (List.replicate 32 0 ++ c))))

def initial : Pol → Int
  | [] => 0
  | a::_ => a

def target (w : Pol) (l h j : Int) : Bool :=
  let k := Int.ofNat (fac 16)
  let q := initial (series (-1) 0 w) - initial (series 1 0 w)
  decide (15254*6*10^44*4*k*mass <
    1000*314159265358^4*(3*k*mass + 4*q + 4*k*(2*(h+j)-72*l)))

theorem massVal : mass = 10^26 := rfl
end ColourChart
#print axioms ColourChart.massVal
