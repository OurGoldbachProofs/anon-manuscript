import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace PrimeSignWindows

noncomputable def extract (f : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  f 1 1 1 - f 1 1 (-1) - f 1 (-1) 1 + f 1 (-1) (-1)
    - f (-1) 1 1 + f (-1) 1 (-1) + f (-1) (-1) 1 - f (-1) (-1) (-1)

theorem positiveRange (x s : ℝ) (hx : |x| ≤ 1) (hs : |s| ≤ 1) :
    1/2 ≤ 1+s*x/2 ∧ 1+s*x/2 ≤ 3/2 := by
  have h : |s*x| ≤ 1 := by
    rw [abs_mul]
    linarith [mul_le_mul_of_nonneg_right hs (abs_nonneg x)]
  obtain ⟨ha,hb⟩ := abs_le.mp h
  constructor <;> linarith

theorem eliminate (f g h : ℝ → ℝ → ℝ) :
    extract (fun a b c => f a b + g b c + h a c) = 0 := by
  unfold extract
  ring

theorem extractTriple (x y z : ℝ) :
    extract (fun a b c => (1+a*x/2)*(1+b*y/2)*(1+c*z/2)) = x*y*z := by
  unfold extract
  ring

theorem commonSign (x y t : ℝ) (hx : x^2=1) (hy : y^2=1) :
    extract (fun a b c => (1+a*x/2)*(1+b*y/2)*(1+c*(t*x*y)/2)) = t := by
  rw [extractTriple]
  calc
    x*y*(t*x*y) = t*x^2*y^2 := by ring
    _ = t := by rw [hx, hy]; ring

theorem coherentSum {ι : Type*} (S : Finset ι) (x y w : ι → ℝ) (t : ℝ)
    (hx : ∀ i ∈ S, (x i)^2=1) (hy : ∀ i ∈ S, (y i)^2=1) :
    (∑ i ∈ S, w i * extract (fun a b c =>
      (1+a*x i/2)*(1+b*y i/2)*(1+c*(t*x i*y i)/2))) = (∑ i ∈ S, w i)*t := by
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i hi => by rw [commonSign _ _ _ (hx i hi) (hy i hi)]

theorem noAdditionalFactor (x y z t r : ℝ) (hr : 0 < r)
    (h : 1-r/10 < x+y+z) (ht : r/3 ≤ t) : 1+r/5 < x+y+z+t := by
  linarith

theorem thinNeighbourhood (x t : ℝ) (hx : x ≤ 3/20) (ht : t ≤ 3/5) :
    1/4 ≤ 1-x-t ∧ x-1/2 ≤ -7/20 ∧ 2*x < 1/2 := by
  refine ⟨?_,?_,?_⟩ <;> linarith

end PrimeSignWindows

#print axioms PrimeSignWindows.positiveRange
#print axioms PrimeSignWindows.eliminate
#print axioms PrimeSignWindows.extractTriple
#print axioms PrimeSignWindows.commonSign
#print axioms PrimeSignWindows.coherentSum
#print axioms PrimeSignWindows.noAdditionalFactor
#print axioms PrimeSignWindows.thinNeighbourhood
