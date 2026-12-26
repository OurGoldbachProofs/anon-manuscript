import AffineShiftedStrip.CartierDeletion.TangentPencil
import AffineShiftedStrip.CartierDeletion.StationarySystem

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

namespace AffineShiftedStrip.CartierDeletion.QuadraticWindow
open Std Lean.Grind

/-- a is the first varying digit. The second block is cut at n-t.
    Nonnegative t means all six variables must lose some tail digits. -/
theorem endpoints (h i j : Nat) (hi : i ≤ 2*h)
    (hp : j < i) :
    let a := (i-j)/3+1
    let n := i-j+1-2*a
    3*a > i-j ∧ n ≤ a ∧ a ≤ h+1 ∧
    (a+h ≤ i-j →
      let t := i-j-a-h
      2*a ≤ i-j+1 ∧ n=(h+1-a)+t ∧ n=(h+1-a-j)+(t+j) ∧
      2*t+j ≤ n ∧ n-(2*t+j)=2*h+1-i) := by
  dsimp
  omega

theorem truncation (h i j a n : Nat) (ha : a=(i-j)/3+1)
    (hp : 2*a ≤ i-j+1) (hj : j ≤ i)
    (hn : n=i-j+1-2*a) :
    (n-(h+1-a-j))+(a+j-(h+1))=i-a-h ∧
    (i-j < a+h → n ≤ h+1-a) := by
  omega

/-- Number of lost rows and columns in the restriction of a symmetric pencil. -/
theorem radical (c w r : Nat) (meet : c ≤ w+2) (rank : w ≤ r) : c ≤ r+2 := by
  omega

/-- Exponent of the number of lifts at a stage with c zero factors.
    Keeping all c into the next stage costs r conditions. -/
theorem same_stage (c r cost gain : Nat) (rank : c ≤ r+2)
    (h : gain ≤ cost+c) : gain ≤ cost+r+2 := by omega

theorem drop_stage (c c' : Nat) (small : c ≤ 6) (drop : c' < c) :
    c+4*c' ≤ 2+4*c := by omega

/-- A nonincreasing sequence of six Smith nullities has at most
    six strict drops. Charge excess at a drop to the lost dimension. -/
theorem smith_telescope (cs : List (Nat × Nat)) (d : Nat) (hd : d ≤ 6)
    (ok : ∀ a ∈ cs, a.1 ≤ 6 ∧ (a.1 ≤ a.2+2 ∨ a.2=0))
    (budget : (cs.map (fun a => if a.1 ≤ a.2+2 then 0 else 1)).sum ≤ d) :
    (cs.map Prod.fst).sum ≤ (cs.map Prod.snd).sum + 2*cs.length+4*d := by
  induction cs generalizing d with
  | nil => simp
  | cons x xs ih =>
    have hx := ok x (by simp)
    have tail : ∀ a ∈ xs, a.1 ≤ 6 ∧ (a.1 ≤ a.2+2 ∨ a.2=0) :=
      fun a ha => ok a (by simp [ha])
    simp only [List.map_cons, List.sum_cons, List.length_cons] at budget ⊢
    split at budget
    · have H := ih d hd tail (by omega)
      omega
    · have H := ih (d-1) (by omega) tail (by omega)
      omega

theorem high_count (n t j : Nat) (lengths : 2*t+j ≤ n) :
    7*n-(6*t+2*j) ≥ 6*t ∧
    6*t+2*j-4*t=2*t+2*j := by omega

/-- Rank of the restricted Hessian from an upper bound on its kernel.
    Artifacts bounded uniformly on the logarithmic scale are omitted. -/
theorem rank_bound (n t j rank : Nat)
    (h : 7*n ≤ rank+(6*t+2*j)+(2*t+2*j)) :
    7*n ≤ rank+8*t+4*j := by omega

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem long_window (h i j a n t e : R)
    (ha : 3*a ≤ i-j+3) (hn : n=i-j+1-2*a)
    (ht : t=i-j-a-h)
    (bound : 2*e ≤ 2*(i-2*j+2-a)-7*n+8*t+4*j) :
    6*e ≤ 13*i-24*h-7*j+12 := by grind

theorem short_window (h i j a n e : R)
    (hj : j ≤ i) (ha : 3*a ≤ i-j+3) (hn : n=i-j+1-2*a)
    (bound : 2*e ≤ 2*(i-2*j+2-a)-7*n+4*(i-a-h)) :
    2*e ≤ 2*i-4*h+6 := by grind

theorem all_depths (i e : R) (hi : 12 ≤ 7*i)
    (bounds : 6*e ≤ 13*i-24 ∨ e ≤ i-2) : 6*e ≤ 13*i-24 := by grind

theorem mixed (s i K w u : R)
    (total : s=i+w) (geom : 6*K ≤ 13*i-24+18*w)
    (mix : 4*u ≤ 2*(s+w-3) ∨ 4*u ≤ 2*K+2*w+s-2) :
    4*u ≤ 2*(s+w-3) ∨ 12*u ≤ 16*s+11*w-30 := by grind

theorem pure (s K u : R) (low : 12 ≤ 7*s)
    (geom : 6*K ≤ 13*s-24)
    (mix : 4*u ≤ 2*(s-3) ∨ 4*u ≤ 2*K+s-2) :
    12*u ≤ 16*s-30 := by grind

theorem union_bound (s u : R) (maximal : 8*s < 15)
    (h : (7*s < 12 ∧ (4*u ≤ 3*s-6 ∨ 4*u ≤ 7*s-12)) ∨
         (12 ≤ 7*s ∧ 12*u ≤ 16*s-30)) : u < 0 := by grind

end AffineShiftedStrip.CartierDeletion.QuadraticWindow
