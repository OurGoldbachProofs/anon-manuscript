import AffineShiftedStrip.CartierDeletion.QuadraticWindow

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 4096

namespace AffineShiftedStrip.CartierDeletion.CartierWindow
open Std Lean.Grind

/-- The tangent pencil over the residue field. Entries are reduced before
    pivoting, with a nonzero pivot equal to its own inverse. -/
def test (t u d e a c : Nat) : Nat :=
  let x := (2*d+2*e)%3
  let y := (2*e+2*u)%3
  let z := (2*d+e+2*u)%3
  let b := (2*d+e+2*t+u)%3
  let w := (d+2*t+u)%3
  let rows := [
    [0,x,y,z,(2*a)%3,c],
    [x,(d+e)%3,b,w,(2*a)%3,c],
    [y,b,y,b,0,(2*c)%3],
    [z,w,b,(d+t)%3,a,c],
    [(2*a)%3,(2*a)%3,0,a,(e+2*t+2*u)%3,0],
    [c,c,(2*c)%3,c,0,(2*d+e+t+u)%3]]
  if TangentPencil.rank 6 rows == 6 then 1 else 0

def count (t u : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => test t u (n/27) (n/9%3) (n/3%3) (n%3) + count t u n

theorem fibre00 : count 0 0 81 = 28 := by decide +kernel
theorem fibre01 : count 0 1 81 = 26 := by decide +kernel
theorem fibre02 : count 0 2 81 = 26 := by decide +kernel
theorem fibre10 : count 1 0 81 = 24 := by decide +kernel
theorem fibre11 : count 1 1 81 = 26 := by decide +kernel
theorem fibre12 : count 1 2 81 = 26 := by decide +kernel
theorem fibre20 : count 2 0 81 = 24 := by decide +kernel
theorem fibre21 : count 2 1 81 = 26 := by decide +kernel
theorem fibre22 : count 2 2 81 = 26 := by decide +kernel

theorem residue_sum :
    let z := count 0 0 81 + count 0 1 81 + count 0 2 81 +
      count 1 0 81 + count 1 1 81 + count 1 2 81 +
      count 2 0 81 + count 2 1 81 + count 2 2 81
    z = 232 ∧ z%3 = 1 := by
  simp [fibre00,fibre01,fibre02,fibre10,fibre11,fibre12,fibre20,fibre21,fibre22]

/-- A surviving monomial of total degree twelve has six exponents two. -/
theorem survivor (es : List Nat) (size : es.length=6) (weight : es.sum=12)
    (even : ∀ e ∈ es, 2 ≤ e) : ∀ e ∈ es, e=2 := by
  have aux (xs : List Nat) (h : ∀ e ∈ xs, 2 ≤ e) : 2*xs.length ≤ xs.sum := by
    induction xs with
    | nil => simp
    | cons a l ih =>
      simp only [List.forall_mem_cons, List.length_cons, List.sum_cons] at *
      have := ih h.2
      omega
  have eq (xs : List Nat) (h : ∀ e ∈ xs, 2 ≤ e) (v : xs.sum = 2*xs.length) :
      ∀ e ∈ xs, e=2 := by
    induction xs with
    | nil => simp
    | cons a l ih =>
      simp only [List.forall_mem_cons, List.sum_cons, List.length_cons] at *
      have := aux l h.2
      exact ⟨by omega, ih h.2 (by omega)⟩
  exact eq es even (by omega)

theorem capped_length (es : List Nat) (t : Nat) (size : es.length=6) :
    (es.map (min t)).sum ≤ min (6*t) es.sum := by
  have aux (xs : List Nat) :
      (xs.map (min t)).sum ≤ xs.length*t ∧ (xs.map (min t)).sum ≤ xs.sum := by
    induction xs with
    | nil => simp
    | cons a l ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul] at *
      omega
  simpa [size, Nat.le_min] using aux es

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- The log determinant grows by at most the budget at one step. -/
theorem small_step (xs : List Int) (a : Int)
    (cap : xs.sum ≤ (xs.length : Int) * a)
    (pos : 0 < xs.length) : ∃ b ∈ xs, b ≤ a := by
  have gt (ys : List Int) (g : ∀ b ∈ ys, a < b) :
      (ys.length : Int) * (a+1) ≤ ys.sum := by
    induction ys with
    | nil => simp
    | cons x l ih =>
      simp only [List.forall_mem_cons, List.length_cons, List.sum_cons] at *
      have h := ih g.2
      rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
      omega
  by_cases h : ∃ b ∈ xs, b ≤ a
  · exact h
  have q := gt xs (by intro b hb; exact Int.lt_of_not_ge (fun he => h ⟨b,hb,he⟩))
  rw [Int.mul_add, Int.mul_one] at q
  omega

/-- Exponents in the top coefficient after twelve differentiations,
    including the Jacobian cubed from changing coordinates. -/
theorem log_volume (k logJ logDen delta err : R)
    (cost : 2*k+logJ ≤ err+12*delta+2*logDen)
    (unit : err ≤ 3*logJ) :
    k ≤ logJ + logDen + 6*delta := by grind

theorem deep (h i j a n t e : R)
    (ha : 3*a ≤ i-j+3) (hn : n=i-j+1-2*a) (ht : t=i-j-a-h)
    (bound : 2*e ≤ 2*(i-2*j+2-a)-7*n+6*t+4*j) :
    2*e ≤ 3*i-6*h-j+3 := by grind

theorem geometric (h i j e : R) (hi : i ≤ 2*h) (hj : 0 ≤ j)
    (cases : 2*e ≤ 3*i-6*h-j+3 ∨ 2*e ≤ 2*i-4*h+9 ∨ e ≤ i-2*h) :
    2*e ≤ 2*i-4*h+9 := by grind

theorem shallow (h i j a n e : R)
    (hj : j ≤ i) (hj0 : 0 ≤ j) (ha : 3*a ≤ i-j+3) (hn : n=i-j+1-2*a)
    (nonneg : 2*i ≥ 3*h)
    (bound : 2*e ≤ 2*(i-2*j+2-a)-7*n+4*(i-a-h) ∨
             2*e ≤ 2*(i-2*j+2-a)-7*n) :
    2*e ≤ 2*i-4*h+9 := by grind

theorem mixed (s i K w u : R) (total : s=i+w) (geom : K ≤ i-2+3*w)
    (mix : 4*u ≤ 2*(s+w-3) ∨ 4*u ≤ 2*K+2*w+s-2) :
    4*u ≤ 2*(s+w-3) ∨ 4*u ≤ 3*s+6*w-6 := by grind

theorem pure (s K u : R) (low : 1 ≤ s) (geom : K ≤ s-2)
    (mix : 4*u ≤ 2*(s-3) ∨ 4*u ≤ 2*K+s-2) :
    4*u ≤ 3*s-6 := by grind

end AffineShiftedStrip.CartierDeletion.CartierWindow
