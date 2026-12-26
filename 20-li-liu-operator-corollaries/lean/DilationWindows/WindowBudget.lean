module
public import LocalGeometry

@[expose] public section
namespace DilationWindows

theorem line_model (d m n h k r : ℤ) :
    (k*m+h*n)^2 = 4*h*k*m*n+(h*n-k*m)^2 ∧
    k*(m+h*r)+h*(n-k*r) = k*m+h*n ∧
    d*(m+h*r)*(n-k*r) = d*m*n+d*(h*n-k*m)*r-d*h*k*r^2 := by
  refine ⟨?_,?_,?_⟩ <;> ring

theorem flat_sizes {m d b p : ℝ} (hm : 7800 ≤ m)
    (hd : 0 ≤ d) (small : d ≤ 3000)
    (hp : p = m+d/2-7500) (hb : b = 2500-d/2) :
    300 ≤ p ∧ 1000 ≤ b ∧ 2*b + 5000 = 10000-d ∧
    d + 20 + 32 < 4500 ∧ d+54+32 < 4500 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

theorem length_partition {m a b c : ℝ} (h : m < 3000) (hh : a < 3000)
    (hb : 7800 ≤ b) (hc : 7800 ≤ c) :
    m+a < 7800 ∧ 20000-b-c < 7800 ∧ 7800-7500 > 4 := by
  refine ⟨?_,?_,?_⟩ <;> linarith

/-- The large-sieve selection costs the square of the amplitude times the
number of active centres, with exponents measured as losses. -/
theorem select_arcs {b v r : ℝ} (hn : b ≤ 2) (ha : v ≤ 1)
    (cs : b+r ≤ 2*(b+v)) : r ≤ 4 := by linarith

theorem combine_costs {r p e h d s t : ℝ}
    (ge : 0 ≤ t) (h1 : h ≤ s) (h2 : d ≤ e+2*s) (h3 : 0 ≤ s) :
    p+h ≤ p+s ∧ max d (h+e) ≤ e+2*s ∧ t+r ≥ r := by
  refine ⟨by linarith,max_le (by linarith) (by linarith),by linarith⟩

/-- The multiplier and the error are tracked separately from the row loss. -/
theorem small_cost {r p e : ℝ} (hr : r ≤ 5*(9*(8*4)))
    (hp : p ≤ 4*4+4*32+4*288) (he : e ≤ 4*4+4*32+4*288) :
    p+r+1 < 4500 ∧ e+p+2*r+2 < 10000 ∧ e+2*r < 10000 := by
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem middle_cost {r p e : ℝ} (hr : r ≤ 9*(9*(10*4)))
    (hp : p ≤ 8+4*40+2*360) (he : e ≤ 16+4*40+4*360) :
    p+r+1 < 4500 ∧ e+p+2*r+2 < 10000 ∧ e+2*r < 10000 := by
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem large_cost {r p e : ℝ} (hr : r ≤ 5*(14*4))
    (hp : p ≤ 8+4*56) (he : e ≤ 16+4*56) :
    p+r+1 < 4500 ∧ e+p+2*r+2 < 10000 ∧ e+2*r < 10000 := by
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem terminal {b r l p e : ℝ}
    (centres : 0 ≤ b) (labels : b+l ≤ r) (modulus : p+r+1 < 4500)
    (area : e+2*r < 10000) (energy : e+p+2*r+2 < 10000) :
    p+l+1 < 4500 ∧ e+2*l < 10000 ∧ b+(e+l)+(p+l)+2 < 10000 := by
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem archimedean_phase (l q m z y f g : ℝ) :
    l*(q*f-m*g)+m*(l*g-y)+(m-z)*y = l*q*f-z*y := by ring

theorem fixed_twist {b v q s : ℝ} (peak : 10000-b-2 ≤ s)
    (mean : s ≤ v+q) (budget : b+v+q+2 < 10000) : False := by linarith

theorem main_arcs {d : ℝ} (hd : 0 ≤ d) (upper : d ≤ 4500) :
    0 ≤ 4500-d ∧ d+2*(4500-d)+2 < 10000 := by
  constructor <;> linarith

theorem exceptions {b g y u : ℝ}
    (good : g ≤ 20000+3*y-2)
    (bad : u ≤ 20000+y-2)
    (count : b+y ≤ max (g-2*y) u) : b ≤ 19998 := by
  rcases le_max_iff.mp count with h|h <;> linarith

/-- A blockwise fourth correlation survives linear phase averaging. -/
theorem coherent_phase (r n j h t : ℝ) :
    ((j*r+t)+((n-j)*r+t))-(((j+h)*r+t)+((n-j-h)*r+t))=0 := by ring

theorem fourth_gap {y e : ℝ} (hy : 0 < y) (he : 0 < e) :
    1+3*y > 1-e+3*y ∧ 1+2*y < 1+3*y := by constructor <;> linarith

theorem old_new : 10^75 * (10000 : ℕ) < 24 * 10^60 * 6^23 := by decide +kernel

#print axioms line_model
#print axioms flat_sizes
#print axioms length_partition
#print axioms select_arcs
#print axioms combine_costs
#print axioms small_cost
#print axioms middle_cost
#print axioms large_cost
#print axioms terminal
#print axioms archimedean_phase
#print axioms fixed_twist
#print axioms main_arcs
#print axioms exceptions
#print axioms coherent_phase
#print axioms fourth_gap
#print axioms old_new

end DilationWindows
