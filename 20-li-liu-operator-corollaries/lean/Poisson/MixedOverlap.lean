import Poisson.MixedRegions
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace Poisson.Mixed.Overlap

/-- The remaining budget, the marked parent and the common trace. -/
abbrev coincident (y z r b s t : ℚ) : Prop :=
  1/3 < y ∧ y < 1/2 ∧ z < y ∧ 0 < r ∧ r < b ∧ b < z ∧ b < 1/4 ∧
  1-2*y < s ∧ s < y ∧ s = z+r ∧ b = 1-y-z ∧ t = b-r ∧ t = 1-y-s

theorem witnesses :
    coincident (23/50) (39/100) (3/100) (3/20) (21/50) (3/25) ∧
    coincident (23/50) (8/25) (1/25) (11/50) (9/25) (9/50) ∧
    (8/25:ℚ) < 1/3 ∧ (23/50-8/25:ℚ)/(11/50) = 7/11 := by
  decide +kernel

theorem sameTrace (y z r b : ℝ) (hb : y+z+b=1) (hr : 0 < r)
    (hu : r < b) (hz : b < z) (hy : z+r < y) :
    b-r=1-y-(z+r) ∧ 0 < b-r ∧ b-r < b ∧ b < y ∧ 1-2*y < z+r := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

/-- On a common interval of length t the two linear primitives
    have endpoint values a and b. -/
theorem linearGram (a b t : ℝ) (ht : 0 < t) :
    t*(a/t)*(b/t) = a*b/t := by
  field_simp

theorem reflected (w a b c d : ℝ) (hw : w^2 = 1) (had : a*d = 0) (hbc : b*c = 0) :
    (a-w*c)*(b-w*d) = a*b+c*d := by
  calc
    _ = a*b-w*(a*d+b*c)+w^2*(c*d) := by ring
    _ = _ := by rw [had, hbc, hw]; ring

/-- Twice the mixed entry is charged when two direct rows are added.
    The reversed rows contribute the same product. -/
theorem doubled (a b c d : ℝ) (h : c*d = a*b) :
    ((a+b)^2+(c+d)^2)/2 - (a^2+c^2)/2 - (b^2+d^2)/2 = 2*(a*b) := by
  calc
    _ = a*b+c*d := by ring
    _ = _ := by rw [h]; ring

theorem separate (x z y b r : ℝ) (hx : 2/5 < x) (hz : z < y) (hy : y < 2/5)
    (hb : r < b) (h : b < z) : x ≠ y ∧ x ≠ z ∧ r < x := by
  exact ⟨ne_of_gt (by linarith), ne_of_gt (by linarith), by linarith⟩

#print axioms witnesses
#print axioms sameTrace
#print axioms linearGram
#print axioms reflected
#print axioms doubled
#print axioms separate
end Poisson.Mixed.Overlap
