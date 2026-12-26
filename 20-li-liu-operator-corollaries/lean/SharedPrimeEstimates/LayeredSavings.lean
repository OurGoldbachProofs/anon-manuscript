module
public import DualRowWalk

@[expose] public section
namespace SharedPrimeEstimates

/-- The bad-centre count multiplies the number of exceptions inside each window. -/
theorem dyadic_average {X Y k d a : ℝ}
    (loss : 2 ≤ d+2*a) (hk : 0 ≤ k) :
    (X-k*d)+(Y-2*k*a)-Y ≤ X-2*k := by
  have h := mul_le_mul_of_nonneg_left loss hk
  linarith

theorem paired_degree {d a b s : ℝ}
    (layer : d+2*s=2) (amp : a+b ≤ s) :
    2*d+2*a+2*b-d ≤ 2 := by linarith

theorem occupied_rows {s z d j : ℝ} (h : z+s ≤ 2*j+d) :
    s-max (d-z) 0 ≤ 2*j := by
  have hl : d-z ≤ max (d-z) 0 := le_max_left _ _
  linarith

theorem rejoin_cost {s z d j : ℝ} (h : z+s ≤ 2*j+d)
    (hd : d ≤ 2) :
    z+4*(s-max (d-z) 0) ≤ 8*j+2 := by
  rcases max_choice (d-z) (0 : ℝ) with a|a
  · have hi := le_max_right (d-z) (0 : ℝ)
    rw [a] at hi ⊢
    linarith
  · have hi := le_max_left (d-z) (0 : ℝ)
    rw [a] at hi ⊢
    linarith

theorem two_flat_differences {b r n B : ℝ}
    (lo : B+r-1+b ≤ n) (hi : b ≤ 1) (large : 4 < B) (hr : 0 ≤ r) :
    4*b < n ∧ 4*b-2*n ≤ 4-2*r-2*B := by constructor <;> linarith

theorem half_prefix {D d : ℝ} (large : 30 < D) (small : d ≤ 7*D/50) :
    d+7 < D/2-3 ∧ 4 < (D-d-D/2)/2 ∧ 9 < D/2 := by
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Walk selection for very small products on the entire open range. -/
theorem tiny_factors {D m a h j k : ℝ} 
    (lo : 500/3 ≤ m) (hi : m ≤ 15*D/100)
    (a1 : 54*D/100 ≤ a) (a2 : a ≤ 54*D/100+m)
    (h1 : 93*D/100-m ≤ h) (h2 : h ≤ 93*D/100)
    (j1 : j*(500/3) ≤ a) (k1 : k*(500/3) ≤ h) :
    10*j < a ∧ a+20*j < D ∧
    2*D+6*j+4*k < a+2*h ∧ h+10*j+2*k < D ∧
    4*j+2*(6*j+2*k)+2 < D ∧ 4*j+6*j+2*k < a ∧ 0 < m := by
  exact ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith⟩

#print axioms dyadic_average
#print axioms paired_degree
#print axioms occupied_rows
#print axioms rejoin_cost
#print axioms two_flat_differences
#print axioms half_prefix
#print axioms tiny_factors

end SharedPrimeEstimates
