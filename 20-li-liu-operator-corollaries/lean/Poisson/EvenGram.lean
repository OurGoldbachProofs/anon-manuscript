import Poisson.EvenKernel
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 90000000
set_option maxRecDepth 60000
namespace Poisson.EvenGram
open Poisson.EvenKernel

abbrev Slot := ℕ × ℕ × ℕ × ℤ
def radix : ℤ := 2^420
def pivot : ℤ := radix^360

/-- Coefficients in reversed unit coordinates. -/
def basis (i : ℕ) : Tape :=
  0 :: (List.range (i+1)).map (fun j =>
    (-1:ℤ)^j*(Nat.choose i j*Nat.choose (i+j) j:ℕ))
def deriv (f : Tape) : Tape :=
  f.tail.zipIdx.map fun (c,i) => c*(i+1:ℕ)
def test (rows : List Slot) : Bool :=
  rows.length == 120 &&
    decide ((rows.map (fun z => z.2.2.2.natAbs)).sum < 10^17) &&
    rows.all (fun (i,j,r,_) => decide (j < i ∧ i ≤ 8 ∧ i+j ≤ 8 ∧ i+j+2 ≤ r ∧ r ≤ 15))

def factors (rows : List Slot) (dv : Bool) : Tape :=
  let a := (List.range 9).map (fun i => ev radix (basis i))
  let b := (List.range 9).map (fun i =>
    ev (radix^19) (if dv then deriv (basis i) else basis i))
  (List.range 16).map fun r =>
    (rows.map fun (i,j,k,w) =>
      if r == k then w*(a[i]!*b[j]!-a[j]!*b[i]!) else 0).sum
def gram (xs : Tape) : Tape :=
  (List.range 31).map fun r =>
    (xs.zipIdx.map fun (z,i) => if i ≤ r then z*xs[r-i]?.getD 0 else 0).sum

/-- Direct simplex moments, and the trace on U + V = 1 divided by U. -/
def simplex (i j : ℕ) (tr : Bool) : ℕ :=
  if tr && i == 0 then 0 else
    let a := if tr then i-1 else i
    let d := if tr then i+j else i+j+2
    Nat.factorial a*Nat.factorial j*(Nat.factorial 40/Nat.factorial d)
def weight (i j : ℕ) (tr tilt : Bool) : ℕ :=
  let a := simplex i j tr
  if tilt then a-simplex i (j+1) false else a
def dual (tr tilt : Bool) : ℤ :=
  let t := (List.range 19).flatMap fun j =>
    (List.range 19).map fun i => (weight i j tr tilt : ℤ)
  ev radix t.reverse
def contract (xs : Tape) (tr tilt : Bool) :=
  let y := dual tr tilt
  xs.map fun x => (((x*y+pivot/2)/pivot+radix/2)%radix-radix/2)
def agree (rows : List Slot) (d v t b : Tape) :=
  let g := gram (factors rows false)
  let gp := gram (factors rows true)
  test rows && contract gp false false == d && contract g false false == v &&
    contract g true false == t && contract gp false true == b

def radius (k a : ℚ) (b : ℕ) : List ℚ :=
  if b == 0 then [2*k*(1-a),-2*k^2] else
    let r := [k,-k]
    let u := (1-a)/2-1/256
    let c : ℚ := if b == 1 then 11/48 else 5/48
    Integrals.mul (k/4) (prod r (Integrals.plus [u^2]
      (Integrals.plus (Integrals.mul u r) (Integrals.mul c (prod r r)))))
def charge (r : List ℚ) (f : Tape) (m : ℕ) :=
  (r.zipIdx.map fun (x,i) =>
    x*(f.zipIdx.map fun (y,j) => (y:ℚ)/(1+i+j+m:ℕ)).sum).sum /
      ((Nat.factorial 40:ℚ)*10^24)

def rootBox (m n a b k : ℕ) := decide
  (k^n*b^m ≤ a^m*(10^64:ℕ)^n ∧ a^m*(10^64:ℕ)^n < (k+1)^n*b^m)
def realBox (k : ℕ) := (k:ℚ)/10^64

theorem sizes :
    (List.range 9).all (fun i => decide (size (basis i) < 2^19)) = true ∧
    (2:ℕ)*9*10^17*2^19*2^19 < 2^100 ∧
    (2:ℕ)^200*361*Nat.factorial 40 < 2^415 ∧
    (List.range 19).all (fun i => (List.range 19).all (fun j =>
      decide (simplex i (j+1) false ≤ simplex i j false ∧
        simplex i j false ≤ Nat.factorial 40 ∧ simplex i j true ≤ Nat.factorial 40))) =
      true := by decide +kernel

theorem overlap (a r y s : ℝ) (ha : 1/3 < r) (hr : r < (1-a)/2)
    (hy : 1-a-r < y) (hs : s ≤ 1-y) :
    1/3 < y ∧ s-y < a ∧ s < (1+a)/2 ∧ s+y ≤ 1 := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem multiplicity (x y z : ℝ) (hx : 1/3 < x) (hy : 1/3 < y)
    (hz : 1/3 < z) : 1 < x+y+z := by linarith

theorem doubleCost (x y : ℝ) : (x+y)^2 ≤ 2*(x^2+y^2) := by
  nlinarith only [sq_nonneg (x-y)]

theorem twice (a r y z : ℝ) (hr : 1/3 < r) (hy : r < y) (hz : r < z)
    (hm : y+z < 1-a) :
    a < 1-(y+z) ∧ 1-(y+z) < 1/3 ∧ y < 1-a-r ∧ z < 1-a-r := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem splitAverages :
    4*((3/4:ℚ)^2/2-(3/4:ℚ)^3/3-(1/2:ℚ)^2/2+(1/2:ℚ)^3/3) = 11/48 ∧
    4*((1/6:ℚ)-(3/4:ℚ)^2/2+(3/4:ℚ)^3/3) = 5/48 := by decide +kernel

theorem extension (u v x t : ℝ) (hu : 0 < u) (hv : 0 < v) :
    t^2/(u+v) ≤ x^2/u + (t-x)^2/v := by
  have h := add_pos hu hv
  field_simp
  nlinarith only [sq_nonneg ((u+v)*x-u*t)]

theorem psd (a b c u v : ℝ) (h : 0 < a) (d : b^2 ≤ a*c) :
    0 ≤ a*u^2+2*b*u*v+c*v^2 := by
  apply nonneg_of_mul_nonneg_right _ h
  nlinarith only [sq_nonneg (a*u+b*v), mul_nonneg (sub_nonneg.mpr d) (sq_nonneg v)]

theorem derivativeBound (U V B q y p u v : ℝ) (hp : 0 < p)
    (ha : 0 < p*U-q^2) (hd : V*q^2-2*B*q*y+U*y^2 ≤ p*(U*V-B^2)) :
    (q*u+y*v)^2/p ≤ U*u^2+2*B*u*v+V*v^2 := by
  have h : (p*B-q*y)^2 ≤ (p*U-q^2)*(p*V-y^2) := by
    nlinarith only [mul_le_mul_of_nonneg_left hd hp.le]
  apply (div_le_iff₀ hp).mpr
  nlinarith only [psd _ _ _ u v ha h]

theorem angularAverage :
    (3/5:ℚ)*(1/5)*2 = 6/25 ∧ (3/7:ℚ)*(3/35) = 9/245 := by decide +kernel

#print axioms psd
#print axioms angularAverage

#print axioms sizes
#print axioms overlap
#print axioms multiplicity
#print axioms doubleCost
#print axioms splitAverages
#print axioms twice
#print axioms extension
#print axioms derivativeBound
end Poisson.EvenGram
