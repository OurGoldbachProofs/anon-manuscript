module
public import PrimeDilation.Grid
@[expose] public section
namespace PrimeDilation

/-- x = 1/5+w. The shorter of the two selected primes has size Q^a. -/
structure PairBox (w u a b p r : ℝ) : Prop where
  width : 0 ≤ w
  mass : 0 ≤ u
  window : w+u < 56/845
  lower : 2/5-w/2 ≤ a
  order : a ≤ b
  upper : b ≤ 2/5+w/3
  size : p = a+b
  height : 1-u ≤ r
  range : r ≤ 1

theorem sampling {w u a b p r : ℝ} (h : PairBox w u a b p r) :
    2*a < r ∧ 2*(r-a) < 2-a ∧ 2-a < 2*r ∧ 1/5+w+2*u < a ∧
    2*p < 2 ∧ p+b < 17/10 ∧ a+u < 1 := by
  obtain ⟨_,_,_,_,_,_,_,_,_⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem asymmetric_lower {x a p u I N R V σ : ℝ} (hn : N = 1+x-u)
    (value : 2*V = 3-x) (thin : I ≤ N+a-σ)
    (cs : 2*N+2*V ≤ 2*(2-p)+I+R) :
    2*p-u-a+σ ≤ R := by linarith

/-- An anisotropic plane gives a denominator of size p+b-k.
There are separate budgets for its two projections. -/
theorem plane {w u a b p r σ k R : ℝ} (h : PairBox w u a b p r)
    (low : 2*p-u-a+σ ≤ R) (sig : 0 ≤ σ)
    (count : R ≤ 6/5+w-u+k)
    (area : R ≤ k+max (3*p+b-2-2*k) (p+b-k-r+a)+(p+b-k-(4/5-w))) :
    3*σ ≤ 3*w+u+(a-2/5) := by
  obtain ⟨_,_,_,_,_,_,_,_,_⟩ := h
  rcases le_total (3*p+b-2-2*k) (p+b-k-r+a) with ha|ha
  · rw [max_eq_right ha] at area
    exfalso; linarith
  · rw [max_eq_left ha] at area
    linarith

/-- k is the exponent for the number of distinct projected product pairs. -/
theorem restricted_slot {w u a b p r σ k R : ℝ} (h : PairBox w u a b p r)
    (low : 2*p-u-a+σ ≤ R) (sig : 0 ≤ σ)
    (count : R ≤ 6/5+w-u+k)
    (ranks : k ≤ 0 ∨ k ≤ 2*p+b-2 ∨
       R ≤ k+max (3*p+b-2-2*k) (p+b-k-r+a)+(p+b-k-(4/5-w))) :
    σ ≤ 5*w/2 ∨ 3*σ ≤ 3*w+u+(a-2/5) := by
  rcases ranks with h₁|h₂|h₃
  · obtain ⟨_,_,_,_,_,_,_,_,_⟩ := h
    left; linarith
  · obtain ⟨_,_,_,_,_,_,_,_,_⟩ := h
    left; linarith
  · exact Or.inr (plane h low sig count h₃)

theorem repeated_prime {w u a b p r : ℝ} (h : PairBox w u a b p r) :
    b+2*a < 2*p-u := by
  obtain ⟨_,_,_,_,_,_,_,_,_⟩ := h
  linarith

theorem vertex_excluded {σ : ℝ} (full : 1/20 ≤ σ)
    (rank : σ ≤ 5*(0:ℝ)/2 ∨ 3*σ ≤ 3*0+1/20+(2/5-2/5)) : False := by
  rcases rank with h|h <;> linarith

#print axioms sampling
#print axioms asymmetric_lower
#print axioms plane
#print axioms restricted_slot
#print axioms repeated_prime
#print axioms vertex_excluded
end PrimeDilation
