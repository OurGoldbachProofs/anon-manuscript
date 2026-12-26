import Poisson.Integrals
import Poisson.Matrix

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace Poisson.Mixed

abbrev Tape := List ℤ
def p : ℚ := 121/625
def eps : ℚ := 1/10^15
def rat (t : Tape) (q : ℕ) := t.map fun x => (x:ℚ)/q
def upper (k : ℕ) (a : ℚ) (lo hi : ℚ) := a*(if a < 0 then lo else hi)^k
def bracket (x : ℚ) (a : ℤ) : Prop := (a:ℚ) ≤ x*10^15 ∧ x*10^15 < a+1
instance (x : ℚ) (a : ℤ) : Decidable (bracket x a) := by unfold bracket; infer_instance

/-- Evaluate an antiderivative after removing the fractional power of its endpoint.
All divisions inside the integer loop have a separate divisibility check. -/
def integrate (a : Tape) (d m t z : ℕ) (ans : ℚ) : Bool :=
  let ds := a.zipIdx.map fun (x,i) => (x,(121+625*(t+i))*m^(t+i))
  0 < d && 0 < z && 0 < m &&
    ds.all (fun (_,v) => z%v == 0) &&
    decide ((625:ℚ) * ((ds.map fun (x,v) => x*(z/v : ℕ)).sum : ℤ) / (z*d:ℕ) = ans)

def unpack (v : List (ℕ × ℕ)) : Tape :=
  v.flatMap fun (n,r) => (List.range n).map fun i =>
    ((r >>> (128*i)) % (2^128:ℕ) : ℕ) - (2^127:ℤ)

def dot (x y : Tape) := (List.zipWith (· * ·) x y).sum
def cost (a : Tape) := (a.map Int.natAbs).sum
def projected (w v : Tape) (r : ℚ) : Prop :=
  v.length = w.length ∧
  -(10^18) < r * 10^41 - (dot w v : ℚ) ∧
  r * 10^41 - (dot w v : ℚ) < 10^18
instance (w v : Tape) (r : ℚ) : Decidable (projected w v r) := by
  unfold projected; infer_instance

def rootTest (k n : ℕ) := decide
  (n^625 * (2*k)^121 ≤ (10^28:ℕ)^625 ∧ (10^28:ℕ)^625 < (n+1)^625 * (2*k)^121)

theorem partitions :
    (1:ℚ)/2 < 5/8 ∧ (5:ℚ)/8 < 3/4 ∧ (3:ℚ)/4 < 7/8 ∧ (7:ℚ)/8 < 1 ∧
    (1:ℚ)/4 < (1-1/6)/3 ∧ (1:ℚ)/3 < (1-1/4)/2 ∧
    (1:ℚ)/2 * (1/8) / 4 = 1/64 ∧
    (1/6:ℚ)^3/(6*2) = 1/2592 ∧ (1/8:ℚ)^4/(24*6) = 1/589824 ∧
    2*((32:ℚ)/16+32^2/512+32^3/16384+32^4/1048576) = 14 := by decide +kernel
#print axioms partitions

theorem tails :
    p = (11/25)^2 ∧ 1/p < 6 ∧ p < 1/4 ∧
    (3:ℕ)^14*10^61 < 32^45 ∧
    (10:ℚ)^34 * 4 /10^61 < 1/10^26 ∧
    6*256^2*64*(10:ℚ)^34/10^61 < eps/10 ∧
    2*(10:ℚ)^9/10^26 < 1/10^14 ∧
    1/10^26 + (20000:ℚ)/10^26 < 1/10^21 := by decide +kernel

theorem endpointMin (u v x t : ℝ) (hu : 0 < u) (hv : 0 < v) :
    x^2/u + (t-x)^2/v = t^2/(u+v) + ((u+v)*x-u*t)^2/(u*v*(u+v)) := by
  have hp : 0 < u+v := by positivity
  field_simp
  ring

theorem separateKnown (a b x y : ℝ) (h : a+b = 0 ∨ x = 0) :
    a*x*y + b*x*y = 0 := by
  rcases h with h | h
  · linear_combination x*y*h
  · simp [h]

theorem secondWindow (d : ℝ) (hd : 1/5 ≤ d) (hu : d ≤ 1/2) :
    0 < 219/100-27/10*(1-d) ∧ 0 < 219/100-9/4*d ∧
    d*(1-d)/4 < (219/100-27/10*(1-d))*(219/100-9/4*d) := by
  refine ⟨by linarith, by linarith, ?_⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hu)]

theorem windowNumbers :
    (1:ℚ)+1/2 > 1 ∧ 2*(1/2:ℚ) = 1 ∧
    (5/2:ℚ)+1/(2*(27/10)) < 27/10 ∧ (2:ℚ)+1/(2*(9/4)) < 9/4 ∧
    (219/100:ℚ) < 1+1/(2*(41892833/10^8)) := by decide +kernel

theorem traceBound (v c t a : ℝ) (hv : 0 < v) (hc : v*t^2 ≤ c) :
    2*a*t-c ≤ a^2/v := by
  apply (le_div_iff₀ hv).mpr
  nlinarith only [mul_le_mul_of_nonneg_left hc hv.le, sq_nonneg (a-v*t)]

theorem tracePair (a t c d v w : ℝ) (hv : 0 < v) (hw : 0 < w)
    (hc : v*t^2 ≤ c) (hd : w*t^2 ≤ d) (u : ℝ) :
    2*a*t-(c+d) ≤ ((1-u)*a)^2/v + (u*a)^2/w := by
  have h := add_le_add (traceBound v c t ((1-u)*a) hv hc)
    (traceBound w d t (u*a) hw hd)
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

theorem ninth (t : ℝ) (hl : 0 ≤ t) (hh : t ≤ 1/2) :
    1 ≤ (1-t)*(1+t+t^2+t^3+t^4+t^5+t^6+t^7+t^8+2*t^9) := by
  nlinarith [mul_nonneg (show 0 ≤ t^9 by positivity) (sub_nonneg.mpr hh)]

theorem smallError (x e : ℝ) :
    (x+e)^2 ≤ 10001/10000*x^2 + 10001*e^2 := by
  nlinarith only [sq_nonneg (x-10000*e)]

#print axioms ninth
#print axioms smallError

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
#print axioms endpointMin
#print axioms separateKnown
#print axioms secondWindow
#print axioms windowNumbers
#print axioms traceBound
#print axioms tracePair
#print axioms endpoints
#print axioms outerBounds
#print axioms traceError
#print axioms inverseBound
end Poisson.Mixed
