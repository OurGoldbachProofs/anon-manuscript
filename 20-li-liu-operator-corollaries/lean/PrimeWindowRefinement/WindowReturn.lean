module
public import PencilFrame

@[expose] public section
namespace PrimeWindowRefinement

/-- The terminal recurrence uses a product of an upper and a lower label. -/
theorem terminal_product (a m f q α g i j : ℝ) :
    a*m*f-q*g-(a*i+q*j) = a*(m*f-q*α-i)+q*(a*α-g-j) := by ring

theorem place_return (a m x z Z : ℝ) :
    Z-a*m*z=(Z-m*x)+m*(x-a*z) := by ring

theorem factor_return {m h t : ℝ} (mul : m=t*h)
    (f q α i d j : ℝ) :
    h*(d*(t*f)-j)-d*q*α-(d*i-h*j)=d*(m*f-q*α-i) := by rw [mul]; ring

theorem count_return {r T ell a b N : ℝ}
    (budget : a+b ≤ 1) (loss : ell ≤ r+a+2*b)
    (ha : 0 ≤ a) (sep : r+2 < N) :
    ell-T < N-T := by linarith

theorem terminal_error {r T ell a b e p : ℝ}
    (budget : a+b ≤ 1) (ha : 0 ≤ a)
    (loss : ell ≤ r+a+2*b) (hp : p ≤ e) :
    max (e+ell-T) (p+ell-T) ≤ r+e-T+2 := by
  rcases max_choice (e+ell-T) (p+ell-T) with h|h <;> rw [h] <;> linarith

theorem twist_cost {p k u e : ℝ} (segments : k ≤ max 0 (e-p))
    (rank : u ≤ k+p) : u ≤ max e p := by
  rcases le_max_iff.mp segments with h|h
  · exact le_trans (by linarith : u ≤ p) (le_max_right _ _)
  · exact le_trans (by linarith : u ≤ e) (le_max_left _ _)

theorem single_twist {Y L b e p k d : ℝ} (sep : L+2*Y-2-b ≤ L+Y+k+p)
    (parts : k ≤ max 0 (e-p)) (cap : max e p ≤ d) (gap : b+2+d < Y) :
    False := by
  have h : k+p ≤ max e p := twist_cost parts (le_refl _)
  linarith

theorem pressure_bound {r d b : ℝ} (hr : r ≤ 146) (hd : d ≤ 160) (hb : b ≤ r) :
    b+2+d < 420 := by linarith

theorem small_atoms {s a b : ℝ} (ha : 2/5 < s+a) (hb : 2/5 < s+b)
    (hc : 2/5 < a+b) : 3/5 < s+a+b := by linarith

theorem two_flat {r u B : ℝ} (span : r ≤ 3) (rr : 0 ≤ r)
    (size : B ≥ 6) (lower : B+r-1 ≤ u) :
    4 < u ∧ 6-2*r+3 < 2*B ∧ 2*r+3 ≤ 9 := by
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem curve_width {y d m : ℝ} (defn : d=3*y-1)
    (hy : y ≤ 1/2) (ly : 1/3 < y) (hm : m ≥ y-d/5) :
    0 < d ∧ d ≤ 1/2 ∧ y-d/5 > 1/3 ∧ 2*d/3 < y-d/5 ∧
    m-1/2+(1-y)/4 ≥ d/20 ∧ (y-d/3-(1-y)/2)/2 = d/12 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem last_merge {y a p e r : ℝ}
    (hy : 1/3 < y) (ha : a ≤ 21*(1-y)/20)
    (rp : p ≤ r) (re : e ≤ r) (hr : 13*r ≤ 1/40) :
    3*(y-e)-34*r > a ∧ p+2*r < y ∧ e+4*r < y := by
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem square_count {a b n c : ℝ}
    (first : a ≤ n-c) (second : b ≤ n-c) :
    max a b ≤ n-c := max_le first second

#print axioms terminal_product
#print axioms place_return
#print axioms factor_return
#print axioms count_return
#print axioms terminal_error
#print axioms twist_cost
#print axioms single_twist
#print axioms pressure_bound
#print axioms small_atoms
#print axioms two_flat
#print axioms curve_width
#print axioms last_merge
#print axioms square_count

end PrimeWindowRefinement
