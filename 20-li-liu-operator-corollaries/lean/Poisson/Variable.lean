import Poisson.Integrals
import Poisson.Matrix

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace Poisson.Mixed

abbrev Tape := List ℤ
def p : ℚ := 169/900
def eps : ℚ := 1/10^15
def rat (t : Tape) (q : ℕ) := t.map fun x => (x:ℚ)/q
def upper (k : ℕ) (a : ℚ) (lo hi : ℚ) := a*(if a < 0 then lo else hi)^k
def bracket (x : ℚ) (a : ℤ) : Prop := (a:ℚ) ≤ x*10^15 ∧ x*10^15 < a+1
instance (x : ℚ) (a : ℤ) : Decidable (bracket x a) := by unfold bracket; infer_instance

/-- Evaluate an antiderivative after removing the fractional power of its endpoint.
All divisions inside the integer loop have a separate divisibility check. -/
def integrate (a : Tape) (d m t z : ℕ) (ans : ℚ) : Bool :=
  let ds := a.zipIdx.map fun (x,i) => (x,(169+900*(t+i))*m^(t+i))
  0 < d && 0 < z && 0 < m &&
    ds.all (fun (_,v) => z%v == 0) &&
    decide ((900:ℚ) * ((ds.map fun (x,v) => x*(z/v : ℕ)).sum : ℤ) / (z*d:ℕ) = ans)

def dot (x y : Tape) := (List.zipWith (· * ·) x y).sum
def cost (a : Tape) := (a.map Int.natAbs).sum
def projected (w v : Tape) (r : ℚ) : Prop :=
  v.length = 324 ∧
  -100000000000000 < r * 10^40 - (dot w v : ℚ) ∧
  r * 10^40 - (dot w v : ℚ) < 100000000000000
instance (w v : Tape) (r : ℚ) : Decidable (projected w v r) := by
  unfold projected; infer_instance

def rootTest (k n : ℕ) := decide
  (n^900 * (2*k)^169 ≤ (10^28:ℕ)^900 ∧ (10^28:ℕ)^900 < (n+1)^900 * (2*k)^169)

theorem tails :
    p = (13/30)^2 ∧ (1:ℚ)/256/4 = 1/1024 ∧
    2*10^40 < (128:ℕ)^14 * Nat.factorial 14 ∧
    2*10^47 < (1024:ℕ)^16 ∧
    ((10:ℚ)^14 * (1/10^40+6/10^47)) < 1/10^24 ∧
    6*256^2*16*(10:ℚ)^14*(1/10^40+6/10^47) < eps/10 ∧
    2*(10:ℚ)^6/10^24 < 1/10^14 ∧
    1/10^24 + (20000:ℚ)/10^26 < 1/10^21 := by decide +kernel

theorem ridge (a b x : ℝ) :
    (a+|x| * b)^2 = (a+x*b)^2 + (if x<0 then -4*x*a*b else 0) := by
  split
  · rename_i h; rw [abs_of_neg h]; ring
  · rename_i h; rw [abs_of_nonneg (le_of_not_gt h)]; ring

theorem traceBound (v c t a : ℝ) (hv : 0 < v) (hc : v*t^2 ≤ c) :
    2*a*t-c ≤ a^2/v := by
  apply (le_div_iff₀ hv).mpr
  nlinarith only [mul_le_mul_of_nonneg_left hc hv.le, sq_nonneg (a-v*t)]

theorem tracePair (a t c d v w : ℝ) (hv : 0 < v) (hw : 0 < w)
    (hc : v*t^2 ≤ c) (hd : w*t^2 ≤ d) (u : ℝ) :
    2*a*t-(c+d) ≤ ((1-7*u/5)*a)^2/v + (7*u/5*a)^2/w := by
  have h := add_le_add (traceBound v c t ((1-7*u/5)*a) hv hc)
    (traceBound w d t (7*u/5*a) hw hd)
  convert h using 1
  ring

theorem endpoints (a b t : ℝ) (ha : 0 < a) (hb : a < b) :
    t^2/a + t^2/(b-a) = t^2/(a*(1-a/b)) := by
  have hp := sub_pos.mpr hb
  have h := ha.trans hb
  have hn : 0 < 1-a/b := sub_pos.mpr ((div_lt_one h).mpr hb)
  field_simp
  ring

theorem outerBounds (t : ℝ) (hh : t ≤ 1/2) :
    1-t^4 = (1-t)*(1+t+t^2+t^3) ∧
    1 ≤ (1-t)*(1+t+t^2+t^3+2*t^4) := by
  constructor
  · ring
  · nlinarith [mul_nonneg (show 0 ≤ t^4 by positivity) (sub_nonneg.mpr hh)]

theorem traceError (x e y h : ℝ) (hy : |e| ≤ |y|+|h|) :
    (x+e)^2 ≤ 101/100*x^2 + 202*(y^2+h^2) := by
  have z := pow_le_pow_left₀ (abs_nonneg e) hy 2
  nlinarith [sq_nonneg (x-100*e), sq_nonneg (|y|-|h|), sq_abs e, sq_abs h, sq_abs y]

theorem inverseBound (u : ℝ) (hu : 0 ≤ u) (hh : u ≤ 1/2) :
    1 ≤ (1-u)*(1+u+2*u^2) ∧ 1 ≤ (1-u)*(1+u/2)^4 := by
  constructor
  · nlinarith [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hh)]
  · have h1 : 1+2*u+3*u^2/2 ≤ (1+u/2)^4 := by
      nlinarith [show 0 ≤ u^3 by positivity, show 0 ≤ u^4 by positivity]
    have h2 : 1 ≤ (1-u)*(1+2*u+3*u^2/2) := by
      nlinarith [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hh),
        mul_nonneg hu (sub_nonneg.mpr hh)]
    exact h2.trans (mul_le_mul_of_nonneg_left h1 (by linarith))

#print axioms tails
#print axioms ridge
#print axioms traceBound
#print axioms tracePair
#print axioms endpoints
#print axioms outerBounds
#print axioms traceError
#print axioms inverseBound
end Poisson.Mixed
