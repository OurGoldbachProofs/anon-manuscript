import Init
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 8000

namespace RootArithmetic
abbrev Row := List Int
abbrev Table := List Row
def gram : Table := [[2,-1,0,0,0,0],[-1,2,-1,0,0,0],[0,-1,2,-1,0,-1],
  [0,0,-1,2,-1,0],[0,0,0,-1,2,0],[0,0,-1,0,0,2]]

def simple : Table :=
  [[2,-2,0,0,0,0],[0,2,-2,0,0,0],[0,0,2,-2,0,0],
    [0,0,0,2,2,0],[-1,-1,-1,-1,-1,-1],[0,0,0,2,-2,0]]
def dot (p q : Row) :=
  (List.zipWith (· * ·) (List.zipWith (· * ·) p q) [1,1,1,1,1,3]).sum

def minor (A : Table) (i j : Nat) := (A.eraseIdx i).map (fun r => r.eraseIdx j)
def det : Nat → Table → Int
  | 0, _ => 1
  | n+1,A => (((A.headD []).zipIdx).map (fun z =>
      if z.1 = 0 then 0 else (-1)^z.2*z.1*det n (minor A 0 z.2))).sum

theorem gramIdentity : simple.map (fun a => simple.map (dot a)) =
    gram.map (fun r => r.map (4 * ·)) := by decide +kernel

theorem determinant : det 6 gram = 3 := by decide +kernel

theorem traceNumerator : ((List.range 6).map (fun i => det 5 (minor gram i i))).sum = 52 := by
  decide +kernel

-- Slots indexed by squared norm. In the odd coset the exponent shift is two.
def base : Nat := 2^64
def square (n : Nat) := n*n
def shell (odd : Bool) (i : Nat) := if odd then i*(i+1) else square i
def mult (odd : Bool) (i : Nat) : Nat := if odd || i != 0 then 2 else 1
def coord (odd : Bool) (q k : Nat) : Nat :=
  ((List.range (k+1)).map (fun i => mult odd i * base^(q*shell odd i))).sum

def sixth (odd : Bool) (i j : Nat) : Nat :=
  let a := i+j+(if odd then 1 else 0)
  let b := (i-j)+(j-i)
  (mult odd i * mult odd j * (a^6 + b^6))/2

def moment (odd : Bool) : Nat :=
  let r := List.range (if odd then 6 else 7)
  (r.map (fun i => (r.map (fun j => sixth odd i j*base^(shell odd i+shell odd j))).sum)).sum

def theta (h : Bool) : Nat :=
  let x := coord false 1 6
  let y := coord true 1 5
  let even := (if h then moment false else x^2)*x^3*coord false 3 3
  let odd := (if h then moment true else y^2)*y^3*coord true 3 2
  even + base^2*(odd/2)
def cell (h : Bool) (n : Nat) := (theta h / base^n) % base

theorem roots : cell false 2 = 72 ∧ cell true 2 = 168 := by decide +kernel

def fac : Nat := ((List.range 36).map (·+1)).foldl (· * ·) 1
def common : Nat := fac^7
def mass : Nat := ((List.range 18).map (fun i =>
  let n := 2*(i+1)
  cell false n * (common/n^4))).sum
def raw : Nat := ((List.range 18).map (fun i =>
  let n := 2*(i+1)
  24 * cell true n * (common/n^7))).sum

-- mass is the unscaled truncated energy. The signed numerator is raw - 6*mass.
theorem alphaData :
    1000*mass < 7353*common ∧
    2000*raw > 9000*mass+4*7353*common ∧
    5000*raw+2*7353*common < 35000*mass := by decide +kernel

end RootArithmetic

#print axioms RootArithmetic.gramIdentity
#print axioms RootArithmetic.determinant
#print axioms RootArithmetic.traceNumerator
#print axioms RootArithmetic.roots
#print axioms RootArithmetic.alphaData
