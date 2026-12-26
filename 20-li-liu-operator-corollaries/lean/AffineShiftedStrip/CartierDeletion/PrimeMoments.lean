import Std

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000

namespace AffineShiftedStrip.CartierDeletion.PrimeMoments
open Std Lean.Grind
variable {R : Type} [CommRing R]

def sum (xs : List R) : R := xs.foldr (· + ·) 0
def second (xs : List R) : R := sum (xs.map (fun x => x*x))
def fourth (xs : List R) : R := sum (xs.map (fun x => x*x*x*x))
def diagonal (xs : List R) : R :=
  xs.foldr (fun x e => 2*x*x*second xs - x*x*x*x + e) 0

theorem pair_sum (xs : List R) (z : R) :
    xs.foldr (fun x e => 2*x*x*z - x*x*x*x + e) 0 =
    2*second xs*z-fourth xs := by
  induction xs with
  | nil => simp [second, fourth, sum]; grind
  | cons a xs ih =>
    simp only [second, fourth, sum, List.map_cons, List.foldr_cons] at *
    grind

theorem diagonal_identity (xs : List R) :
    diagonal xs = 2*second xs*second xs-fourth xs := by
  exact pair_sum xs (second xs)

theorem phase_pair_count (m : Nat) :
    m*m + m*(m-1) + m = 2*m*m := by
  cases m <;> grind

/-- The prime and composite lists need not have the same cardinality. -/
def count (xs : List R) : R := xs.foldr (fun _ z => z+1) 0

def change (n : R) (xs : List R) : R := sum (xs.map (fun x => (x-n)*(x-n)))

theorem change_identity (xs : List R) (n : R) :
    change n xs = second xs - 2*n*sum xs + count xs*n*n := by
  induction xs with
  | nil => simp [change, second, sum, count]; grind
  | cons x xs ih =>
    simp only [change, second, sum, List.map_cons, List.foldr_cons, count] at *
    grind

theorem redistribution (p bad semi : List R) (n B C : R)
    (mass : sum p+sum bad+sum semi=count p*n+B)
    (energy : second p+second bad+second semi=count p*n*n+C) :
    change n p + second bad + change n semi =
      C-2*n*B+2*n*sum bad+count semi*n*n := by
  rw [change_identity, change_identity]
  grind

def row (xs : List R) (x : R) := sum (xs.map (fun y => x*y))
def gram (xs : List R) := sum (xs.map (row xs))

theorem row_sum (xs : List R) (x : R) : row xs x=x*sum xs := by
  induction xs with
  | nil => simp [row, sum]; grind
  | cons y ys ih =>
    simp only [row, sum, List.map_cons, List.foldr_cons] at *
    grind

theorem bilinear_sum (xs ys : List R) :
    sum (xs.map (row ys))=sum xs*sum ys := by
  induction xs with
  | nil => simp [sum]; grind
  | cons x xs ih =>
    have h := row_sum ys x
    simp only [sum, List.map_cons, List.foldr_cons] at *
    grind

theorem square_sum (xs : List R) : gram xs=sum xs*sum xs :=
  bilinear_sum xs xs

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem square_nonnegative (x : R) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact OrderedRing.mul_nonneg h h
  · have hn : 0 ≤ -x := by grind
    have h' := OrderedRing.mul_nonneg hn hn
    grind

theorem positive_kernel (xs ys : List R) :
    0 ≤ gram xs+gram ys := by
  rw [square_sum, square_sum]
  have hx := square_nonnegative (sum xs)
  have hy := square_nonnegative (sum ys)
  grind

/-- For a pair of inverse roots the coordinates are the real and imaginary
    parts of consecutive powers of their quotient. c is the real shift. -/
theorem shift_kernel (xs ys : List R) (c : R) (hc : c ≤ 1) :
    c*(gram xs+gram ys) ≤ gram xs+gram ys := by
  have h : 0 ≤ 1-c := by grind
  have hp := OrderedRing.mul_nonneg h (positive_kernel xs ys)
  grind

abbrev PairData (R : Type) := R × List R × List R

def kernels (pairs : List (PairData R)) : R :=
  sum (pairs.map (fun a => gram a.2.1+gram a.2.2))

def translated (pairs : List (PairData R)) : R :=
  sum (pairs.map (fun a => a.1*(gram a.2.1+gram a.2.2)))

theorem shift_all (pairs : List (PairData R))
    (hc : ∀ a ∈ pairs, a.1 ≤ 1) : translated pairs ≤ kernels pairs := by
  induction pairs with
  | nil => simp [translated, kernels, sum]
  | cons a xs ih =>
    have h := shift_kernel a.2.1 a.2.2 a.1 (hc a (by simp))
    have g := ih (fun b hb => hc b (by simp [hb]))
    simp only [translated, kernels, sum, List.map_cons, List.foldr_cons] at *
    grind

theorem fourth_cap (xs : List R) (d : R)
    (cap : ∀ x ∈ xs, x*x ≤ d*d) : fourth xs ≤ d*d*second xs := by
  induction xs with
  | nil => simp [fourth, second, sum]; grind
  | cons x xs ih =>
    have c : 0 ≤ d*d-x*x := by have := cap x (by simp); grind
    have hc := OrderedRing.mul_nonneg c (square_nonnegative x)
    have hp := ih (fun y hy => cap y (by simp [hy]))
    simp only [fourth, second, sum, List.map_cons, List.foldr_cons] at *
    grind

theorem window (pairs : List (PairData R)) (xs : List R) (d B C : R)
    (hc : ∀ a ∈ pairs, a.1 ≤ 1) (cap : ∀ x ∈ xs, x*x ≤ d*d)
    (tent : second xs ≤ 4*translated pairs+C)
    (low : kernels pairs ≤ B) :
    fourth xs ≤ d*d*(4*B+C) := by
  have h := shift_all pairs hc
  have g := fourth_cap xs d cap
  have z : 0 ≤ 4*B+C-second xs := by grind
  have k := OrderedRing.mul_nonneg (square_nonnegative d) z
  grind

theorem stability (p w u : R) (bound : 2*u ≤ p+w-1)
    (hp : p ≤ 0) (hw : 2*w ≤ -1) : 4*u ≤ -3 := by
  grind

theorem necessary_cost (p w u : R) (bound : 2*u ≤ p+w-1)
    (hu : -1 ≤ 2*u) (hw : 2*w ≤ -1) : 1 ≤ 2*p := by
  grind

theorem interpolation (a x u ε : R) (ha : 0 ≤ a) (hh : 2*a ≤ 1)
    (short : 2*u ≤ (1-2*a)*x-1)
    (spectral : 4*u ≤ 4-ε-4*a*x) :
    4*u ≤ 4-ε-12*a+2*a*ε := by
  by_cases h : 2*x ≤ 6-ε
  · have h₁ : 0 ≤ 1-2*a := by grind
    have h₂ : 0 ≤ 6-ε-2*x := by grind
    have h₃ := OrderedRing.mul_nonneg h₁ h₂
    grind
  · have h₂ : 0 ≤ 2*x+ε-6 := by grind
    have h₃ := OrderedRing.mul_nonneg ha h₂
    grind

end AffineShiftedStrip.CartierDeletion.PrimeMoments
