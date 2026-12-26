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
  joinBits 72 row.1*joinBits (72*n) row.2 - joinBits 72 row.2*joinBits (72*n) row.1

/-- Simultaneous nonnegativity of the two shifted antisymmetric matrices. -/
def testBound (n m : ℕ) (fs : Factors) :=
  let total := (fs.map (difference n)).sum
  let copies := ((1 <<< (72*n*n))-1:ℕ)/((1 <<< 72)-1)
  let mask := copies <<< 71
  let test := fun z : ℤ => decide (0 ≤ z) && (z.toNat &&& mask) == 0
  let valid := fun t : Tape =>
    t.length == n && t.all (fun x => decide (x.natAbs < 4*10^9))
  decide (0 < n ∧ n ≤ 140 ∧ m < 10^18 ∧ fs.length ≤ 16) &&
    fs.all (fun p => valid p.1 && valid p.2) &&
    test (((m*copies:ℕ):ℤ)+total) && test (((m*copies:ℕ):ℤ)-total)

def upperBound (a : ℚ) (m : ℕ) :=
  (8/5:ℚ)*((m:ℚ)/10^18+288/10^9+512*(1-2*a)^18/(2*a))
def single (a t : ℚ) :=
  (1/2-a)^3*t^2/12*(1/(3*(1+a)*(3/1250))+2/(3*(51/2500)))
def double (a t : ℚ) := 9*(1/3-a)^4*t^2/(12*24*(51/2500))

theorem limits :
    (32:ℕ)*(4*10^9)^2+10^18 < 2^71 ∧
    (32:ℕ)*(8*10^9+1) < 288*10^9 ∧
    (8/5:ℚ)^3 > 4 ∧ (3/1250:ℚ)+3/50*(3/10) = 51/2500 ∧
    (2/3:ℚ)*(3/10)^2*(2/5)^2/4 = 3/1250 := by decide +kernel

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
