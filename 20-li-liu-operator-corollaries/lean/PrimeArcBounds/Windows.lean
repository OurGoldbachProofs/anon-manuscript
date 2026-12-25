module
public import Boundary

@[expose] public section
namespace PrimeArcBounds

/-- A prime in the fixed pair divides the denominator. The improved
grid estimate for one projection pays for the other fiber. -/
theorem exceptional_prime {η δ u s e a v H w z : ℝ} (h : Strip η δ u s e a)
    (hh : H ≤ 32/155) (hz : z ≤ 234/155) (hw : 6/5 ≤ w)
    (hw' : w ≤ z) (hv : v ≤ u) :
    2*H+z-w+2*max 0 (2*w-2-2*a)-(1-s+u)-a+v < 0 := by
  obtain ⟨_,hi,hg,_,hu,hc,_,hs,_,hl,_⟩ := h
  rcases le_max_iff.mp (le_refl (max 0 (2*w-2-2*a))) with h'|h' <;> linarith

/-- The scale factor of the real error survives projection. -/
theorem transfer_height {q a b C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hi : b ≤ C * a + C * q) (low : a ≤ C * b + C * q) :
    b+q ≤ (C+1)*(a+q) ∧ a+q ≤ (C+1)*(b+q) := by
  constructor
  · linarith
  · linarith

/-- A finite positive sum with a pair-difference multiplicity budget. -/
theorem total_residues {ι κ : Type*} (q : Finset ι) (b : Finset κ)
    (charge : ι → κ → ℝ) (base cost : ℝ)
    (cap : ∀ j ∈ b, ∑ i ∈ q, charge i j ≤ cost) :
    (∑ i ∈ q, (base+∑ j ∈ b, charge i j)) ≤ q.card*base+b.card*cost := by
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_comm]
  apply add_le_add le_rfl
  simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum cap

/-- The Mellin transform L1 estimate after demodulation, squared. -/
theorem mellin_bound (X W b : ℝ) (hX : X ≠ 0) (hw : W ≠ 0) :
    (X/W+b*W)*W = X+b*W^2 ∧ X*(1+b*W^2/X) = X+b*W^2 := by
  constructor
  · rw [add_mul, div_mul_cancel₀ _ hw]; ring
  · rw [mul_add, mul_one, mul_div_cancel₀ _ hX]

theorem arc_errors {θ m q v : ℝ} (hm : m = θ-1/2)
    (hq : q ≤ m) (hb : q+v ≤ -m) :
    q+1 ≤ 2*θ-m ∧ q+2*θ+v ≤ 2*θ-m ∧
    2*θ-m+θ-2*θ = 1/2 := by
  refine ⟨?_,?_,?_⟩ <;> linarith

/-- The two sides of the optimal Dirichlet denominator cut. -/
theorem balance (θ m : ℝ) :
    θ+1/2 ≤ max (1+m) (2*θ-m) ∧
    (max (1+m) (2*θ-m) = θ+1/2 ↔ m = θ-1/2) := by
  have a := le_max_left (1+m) (2*θ-m)
  have b := le_max_right (1+m) (2*θ-m)
  refine ⟨by linarith,fun h => by linarith,fun h => ?_⟩
  exact le_antisymm (max_le (by linarith) (by linarith)) (by linarith)

theorem count_blocks {γ z : ℝ} (hg : 1/2 < γ) (hz : z < 1/2) :
    1/2 + max 0 (γ-(1-z)) < γ ∧
    γ-(1/2 + max 0 (γ-(1-z))) = min (γ-1/2) (1/2-z) := by
  rcases le_total 0 (γ-(1-z)) with h|h
  · rw [max_eq_right h, min_eq_right (by linarith : 1/2-z ≤ γ-1/2)]
    constructor <;> linarith
  · rw [max_eq_left h, min_eq_left (by linarith : γ-1/2 ≤ 1/2-z)]
    constructor <;> linarith

theorem direct_row_loss {γ z b L : ℝ} (hl : L ≤ 1/3)
    (h : 2*z+max b (γ-L) < γ) : z < 1/6 := by
  linarith [le_max_right b (γ-L)]

theorem new_window :
    (1/2:ℝ) < 3/5 ∧ (2/5:ℝ) < 1/2 ∧ (3/5:ℝ) < 2*(2/5) ∧
    (1:ℝ) < 3*(2/5) ∧ (1/2:ℝ)+max 0 (3/5-(1-2/5)) = 1/2 := by norm_num

theorem parseval_exponents :
    -(17/40:ℝ)-2*(3/40)+23/40 = 0 ∧
    -(17/40:ℝ)-4*(3/40)+4*(23/40) = 63/40 ∧
    63/40 < 3*(23/40:ℝ) ∧ 4*(23/40:ℝ)-63/40 = 29/40 := by norm_num

#print axioms exceptional_prime
#print axioms transfer_height
#print axioms total_residues
#print axioms mellin_bound
#print axioms arc_errors
#print axioms balance
#print axioms count_blocks
#print axioms direct_row_loss
#print axioms new_window
#print axioms parseval_exponents
end PrimeArcBounds
