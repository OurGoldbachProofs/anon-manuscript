import Poisson.EvenKernel
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 90000000
set_option maxRecDepth 60000
namespace Poisson.EvenGram
open Poisson.EvenKernel

abbrev Slot := ℕ × ℕ × ℕ × ℤ
def radix : ℤ := 2^384
def pivot : ℤ := radix^288

/-- Coefficients in reversed unit coordinates. -/
def basis (i : ℕ) : Tape :=
  0 :: (List.range (i+1)).map (fun j =>
    (-1:ℤ)^j*(Nat.choose i j*Nat.choose (i+j) j:ℕ))
def deriv (f : Tape) : Tape :=
  f.tail.zipIdx.map fun (c,i) => c*(i+1:ℕ)
def test (rows : List Slot) : Bool :=
  rows.length == 80 &&
    decide ((rows.map (fun z => z.2.2.2.natAbs)).sum < 10^15) &&
    rows.all (fun (i,j,r,_) => decide (j < i ∧ i ≤ 7 ∧ i+j+2 ≤ r ∧ r ≤ 13))

def factors (rows : List Slot) (dv : Bool) : Tape :=
  let a := (List.range 8).map (fun i => ev radix (basis i))
  let b := (List.range 8).map (fun i =>
    ev (radix^17) (if dv then deriv (basis i) else basis i))
  (List.range 14).map fun r =>
    (rows.map fun (i,j,k,w) =>
      if r == k then w*(a[i]!*b[j]!-a[j]!*b[i]!) else 0).sum
def gram (xs : Tape) : Tape :=
  (List.range 27).map fun r =>
    (xs.zipIdx.map fun (z,i) => if i ≤ r then z*xs[r-i]?.getD 0 else 0).sum

/-- Direct simplex moments, and the trace on U + V = 1 divided by U. -/
def simplex (i j : ℕ) (tr : Bool) : ℕ :=
  if tr && i == 0 then 0 else
    let a := if tr then i-1 else i
    let d := if tr then i+j else i+j+2
    Nat.factorial a*Nat.factorial j*(Nat.factorial 40/Nat.factorial d)
def dual (tr : Bool) : ℤ :=
  let t := (List.range 17).flatMap fun j =>
    (List.range 17).map fun i => (simplex i j tr : ℤ)
  ev radix t.reverse
def contract (xs : Tape) (tr : Bool) :=
  let y := dual tr
  xs.map fun x => (((x*y+pivot/2)/pivot+radix/2)%radix-radix/2)
def agree (rows : List Slot) (d v t : Tape) :=
  let g := gram (factors rows false)
  let gp := gram (factors rows true)
  test rows && contract gp false == d && contract g false == v && contract g true == t

def radius (k a : ℚ) (b : ℕ) : List ℚ :=
  if b == 0 then [k*(1+a)/9,k^2/9]
  else if b == 1 then [k*(1-a),-k^2] else
    let r := [k,-k]
    Integrals.mul (k/2) (prod r (Integrals.plus [1/9]
      (Integrals.plus (Integrals.mul (1/3) r) (Integrals.mul (1/6) (prod r r)))))
def charge (r : List ℚ) (f : Tape) (m : ℕ) :=
  (r.zipIdx.map fun (x,i) =>
    x*(f.zipIdx.map fun (y,j) => (y:ℚ)/(1+i+j+m:ℕ)).sum).sum /
      ((Nat.factorial 40:ℚ)*10^24)

def rootBox (m n a b k : ℕ) := decide
  (k^n*b^m ≤ a^m*(10^64:ℕ)^n ∧ a^m*(10^64:ℕ)^n < (k+1)^n*b^m)
def realBox (k : ℕ) := (k:ℚ)/10^64

theorem sizes :
    (List.range 8).all (fun i => decide (size (basis i) < 2^16)) = true ∧
    (2:ℕ)*8*10^15*2^16*2^16 < 2^87 ∧
    (2:ℕ)^174*289*Nat.factorial 40 < 2^380 ∧
    (List.range 17).all (fun i => (List.range 17).all (fun j =>
      decide (simplex i j false ≤ Nat.factorial 40 ∧ simplex i j true ≤ Nat.factorial 40))) =
      true := by decide +kernel

theorem small (a y : ℝ) (ha : 1/4 < a) (hy : (1+a)/3 < y) (hm : y ≤ 1/2) :
    a ≤ 1+a-2*y ∧ 1+a-2*y < y ∧ 2*y ≤ 1 ∧ y < (1+a)/2 := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith
theorem large (a y : ℝ) (ha : 1/4 < a) (hy : 1/2 ≤ y) (hm : y < 1-a) :
    a < 1-y ∧ 1-y ≤ y ∧ 1-y < (1+a)/2 := by
  refine ⟨?_,?_,?_⟩ <;> linarith
theorem twice (a y z : ℝ) (ha : 1/4 < a) (hy : 1/3 < y) (hz : 1/3 < z)
    (hm : y+z < 1-a) :
    a < 1-(y+z) ∧ 1-(y+z) < 1/3 ∧ y < (1+a)/3 ∧ z < (1+a)/3 := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem extension (u v x t : ℝ) (hu : 0 < u) (hv : 0 < v) :
    t^2/(u+v) ≤ x^2/u + (t-x)^2/v := by
  have h := add_pos hu hv
  field_simp
  nlinarith only [sq_nonneg ((u+v)*x-u*t)]

theorem derivativeBound (u v : ℝ) :
    (u+v)^2 ≤ 6/5*u^2+6*v^2 := by
  nlinarith only [sq_nonneg (u-5*v)]

#print axioms sizes
#print axioms small
#print axioms large
#print axioms twice
#print axioms extension
#print axioms derivativeBound
end Poisson.EvenGram
