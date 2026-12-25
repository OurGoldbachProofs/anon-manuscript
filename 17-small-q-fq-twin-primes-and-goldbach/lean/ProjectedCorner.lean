import Std

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000

namespace ProjectedCorner
open Std Lean.Grind
variable {R : Type} [CommRing R]

def total (xs : List R) : R := xs.foldr (· + ·) 0

def count (xs : List R) : R := xs.foldr (fun _ n => n + 1) 0

def squares (xs : List R) : R := total (xs.map fun x => x*x)

def differences (xs : List R) (a : R) : R :=
  total (xs.map fun x => (a-x)*(a-x))

def pairs (xs ys : List R) : R := total (xs.map (differences ys))

theorem one_row (xs : List R) (a : R) :
    differences xs a = count xs*a*a-2*a*total xs+squares xs := by
  induction xs with
  | nil => simp [differences, squares, total, count]; grind
  | cons y ys h =>
    simp only [differences, squares, total, List.map_cons, List.foldr_cons, count] at *
    grind

theorem all_rows (xs ys : List R) :
    pairs xs ys = count ys*squares xs-2*total xs*total ys+count xs*squares ys := by
  induction xs with
  | nil => simp [pairs, squares, total, count]; grind
  | cons y zs h =>
    have h' := one_row ys y
    simp only [pairs, squares, total, List.map_cons, List.foldr_cons, count] at *
    grind

/-- Unnormalized identity within each record, valid even on a singleton. -/
theorem record_variance (xs : List R) :
    2*count xs*squares xs = pairs xs xs + 2*total xs*total xs := by
  have h := all_rows xs xs
  grind

theorem two_tables (v w : R) :
    (v+w)*(v+w)+(v-w)*(v-w) = 2*v*v+2*w*w := by
  grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Interpolate the arbitrary-sign first moment against both pointwise caps. -/
theorem sign_corner (a x u η : R) (half : 2*a ≤ 1) (quarter : 1 ≤ 4*a)
    (left : 4*u ≤ (2-4*a)*x - 2 - 2*η)
    (right : 4*u ≤ (1-4*a)*x + 1 - 2*η) :
    4*u ≤ 4 - 12*a - 2*η := by
  by_cases h : x ≤ 3
  · have h₁ : 0 ≤ 2-4*a := by grind
    have h₂ : 0 ≤ 3-x := by grind
    have h₃ := OrderedRing.mul_nonneg h₁ h₂
    grind
  · have h₁ : 0 ≤ 4*a-1 := by grind
    have h₂ : 0 ≤ x-3 := by grind
    have h₃ := OrderedRing.mul_nonneg h₁ h₂
    grind

theorem projected (a x u α : R) (half : 2*a ≤ 1) (quarter : 1 ≤ 4*a)
    (left : 4*u ≤ (2-4*a)*x-3+4*α)
    (right : 4*u ≤ (1-4*a)*x+4*α) :
    4*u ≤ 3-12*a+4*α := by
  by_cases h : x ≤ 3
  · have h₁ : 0 ≤ 2-4*a := by grind
    have h₂ : 0 ≤ 3-x := by grind
    have h₃ := OrderedRing.mul_nonneg h₁ h₂
    grind
  · have h₁ : 0 ≤ 4*a-1 := by grind
    have h₂ : 0 ≤ x-3 := by grind
    have h₃ := OrderedRing.mul_nonneg h₁ h₂
    grind

theorem sign_saving (a η u : R) (ha : 2 < 6*a+η)
    (bound : 4*u ≤ 4-12*a-2*η) : u < 0 := by
  grind

theorem pair_corner (a x u δ : R) (half : 2*a ≤ 1) (ha : 0 ≤ a)
    (left : 2*u ≤ (1-2*a)*x-1-δ) (right : u ≤ 1-a*x) :
    u ≤ 1-a*(3+δ) := by
  by_cases h : x ≤ 3+δ
  · have h₁ : 0 ≤ 1-2*a := by grind
    have h₂ : 0 ≤ 3+δ-x := by grind
    have h₃ := OrderedRing.mul_nonneg h₁ h₂
    grind
  · have h₂ : 0 ≤ x-(3+δ) := by grind
    have h₃ := OrderedRing.mul_nonneg ha h₂
    grind

/-- Degree bookkeeping for the constraints common to neighbouring moduli. -/
theorem near_denominator (d D k j b : Int)
    (hz : D+k ≤ d-j) (live : d-b < D+2*k) : j-b < k := by
  omega

theorem energy_window (t r v : R)
    (near : v ≤ 2-t) (scale : r=3-2*t) (ht : 0 ≤ t) :
    (1 ≤ r ∧ v ≤ 2) ∨ (-1 ≤ r ∧ r ≤ 1 ∧ 2*v ≤ 3+r) ∨
    (r ≤ -1 ∧ v ≤ 1) := by
  grind

theorem fourth_moment (u ε m : R) (moment : m ≤ 4-ε) (holder : 4*u+6 ≤ m) :
    4*u ≤ -2-ε := by
  grind

theorem spectral_interpolation (a x u ε : R) (ha : 0 ≤ a) (hh : 2*a ≤ 1)
    (short : 2*u ≤ (1-2*a)*x - 1)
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

end ProjectedCorner
