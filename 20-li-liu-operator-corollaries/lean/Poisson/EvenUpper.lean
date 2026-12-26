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
  joinBits 96 row.1*joinBits (96*n) row.2 - joinBits 96 row.2*joinBits (96*n) row.1

/-- Simultaneous nonnegativity of the two shifted antisymmetric matrices. -/
def testBound (n m : ℕ) (fs : Factors) :=
  let total := (fs.map (difference n)).sum
  let copies := ((1 <<< (96*n*n))-1:ℕ)/((1 <<< 96)-1)
  let mask := copies <<< 95
  let test := fun z : ℤ => decide (0 ≤ z) && (z.toNat &&& mask) == 0
  let valid := fun t : Tape =>
    t.length == n && t.all (fun x => decide (x.natAbs < 64*10^11))
  decide (0 < n ∧ n ≤ 180 ∧ m < 10^25 ∧ fs.length ≤ 32) &&
    fs.all (fun p => valid p.1 && valid p.2) &&
    test (((m*copies:ℕ):ℤ)+total) && test (((m*copies:ℕ):ℤ)-total)

def upperBound (a : ℚ) (m : ℕ) :=
  (8/5:ℚ)*((m:ℚ)/10^22+84/10^9+1048576*(1-2*a)^34/(2*a))
def single (a t m : ℚ) := (1/3)^3*t^2/(12*3*2*(2/3-a)*m)
def double (a t m : ℚ) := 9*(1/3-a)^4*t^2/(12*24*m)

theorem limits :
    (64:ℕ)*(64*10^11)^2+10^25 < 2^95 ∧
    (64:ℕ)*(128*10^11+1) < 84*10^13 ∧
    (8/5:ℚ)^3 > 4 ∧ 4*32*(64:ℕ)^2*2 = 1048576 := by decide +kernel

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
