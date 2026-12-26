import Poisson.EvenGram
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 90000000
set_option maxRecDepth 60000
namespace Poisson.EvenUpper
open Poisson.EvenKernel

abbrev Factors := List (Tape × Tape)
def joinBits (step : ℕ) (f : Tape) :=
  let pos := f.foldr (fun x (n : ℕ) => x.toNat + (n <<< step)) 0
  let neg := f.foldr (fun x (n : ℕ) => (-x).toNat + (n <<< step)) 0
  (pos:ℤ) - neg
def difference (n : ℕ) (row : Tape × Tape) : ℤ :=
  joinBits 100 row.1*joinBits (100*n) row.2 - joinBits 100 row.2*joinBits (100*n) row.1

/-- Simultaneous nonnegativity of the two shifted antisymmetric matrices. -/
def tiltMatrix (n : ℕ) :=
  let v := (List.range n).map fun i => (i:ℤ)
  let w := v.map fun x => x*x
  let a := List.replicate n (1:ℤ)
  joinBits 100 w * joinBits (100*n) a + joinBits 100 a * joinBits (100*n) w -
    2 * joinBits 100 v * joinBits (100*n) v
def testBound (n m r : ℕ) (fs : Factors) :=
  let total := (fs.map (difference n)).sum
  let copies := ((1 <<< (100*n*n))-1:ℕ)/((1 <<< 100)-1)
  let pad : ℤ := (m*copies:ℕ) + (r:ℤ)*tiltMatrix n
  let mask := copies <<< 99
  let test := fun z : ℤ => decide (0 ≤ z) && (z.toNat &&& mask) == 0
  let valid := fun t : Tape =>
    t.length == n && t.all (fun x => decide (x.natAbs < 256*10^11))
  decide (0 < n ∧ n ≤ 180 ∧ m+r*(n-1)^2 < 10^25 ∧ fs.length ≤ 32) &&
    fs.all (fun p => valid p.1 && valid p.2) &&
    test (pad+total) && test (pad-total)

def upperBound (a : ℚ) (m : ℕ) :=
  (8/5:ℚ)*((m:ℚ)/10^22+330/10^9+16777216*(1-2*a)^34/(2*a))
def single (a k u v m : ℚ) :=
  k^3*(u^2+6/25*u*v+9/245*v^2)*(33/50)^2/(12*3*2*(1-a-k)*m)
def double (k t m : ℚ) := 9*k^4*t^2*(33/50)^4/(12*24*m)

theorem limits :
    (64:ℕ)*(256*10^11)^2+10^25 < 2^99 ∧
    (64:ℕ)*(512*10^11+1) < 330*10^13 ∧
    (8/5:ℚ)^3 > 4 ∧ 4*32*(256:ℕ)^2*2 = 16777216 := by decide +kernel

theorem dual (w z d t : ℝ) (hw : 0 < w) (hd : 0 < d) :
    z*t - d*t^2/(2*w) ≤ w*z^2/(2*d) := by
  field_simp
  nlinarith only [sq_nonneg (d*t-w*z)]

theorem swap (f g t r : ℝ) (h : t+r = 0) :
    f*t+g*r = (f-g)*t := by linear_combination g*h

#print axioms limits
#print axioms dual
#print axioms swap
end Poisson.EvenUpper
