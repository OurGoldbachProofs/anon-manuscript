module
public import PencilFrame

@[expose] public section
namespace PrimeWindowRefinement

/-- Real errors have to be kept as well as residue classes. -/
theorem residual_identity (p s q x y i j J : ℝ) :
    p*(q*x-i)-s*(q*y-j) = q*(p*x-s*y-J) - (p*i-s*j-q*J) := by ring

theorem quotient_error {q p s x y i j J : ℝ}
    (row : p*i-s*j=q*J) :
    p*(q*x-i)-s*(q*y-j) = q*(p*x-s*y-J) := by
  rw [residual_identity p s q x y i j J, row]
  ring

theorem bounded_lift {q P Δ X : ℝ}
    (width : Δ ≤ q*P) (h : 0 < P) (collision : P*X ≤ Δ) :
    X ≤ q := by
  exact le_of_mul_le_mul_left (by rw [mul_comm P q]; exact collision.trans width) h

theorem projection_budget {n a g ν : ℝ} (sample : n ≤ ν-g) (sep : a ≤ g) :
    2*n + 2*a - ν ≤ n+a := by linarith

theorem energy_split {n a g ν low hi sum : ℝ}
    (sample : n ≤ ν-g) (sep : a ≤ g)
    (main : low ≤ 2*n+2*a-ν)
    (rest : hi ≤ n+a) (total : sum ≤ max low hi) :
    sum ≤ n+a := le_trans total (max_le (main.trans (projection_budget sample sep)) rest)

theorem small_modes {n a ν q j : ℝ} (trivial : j ≤ 2*n+2*a)
    (err : q ≤ ν) : j-q-(ν-q) ≤ 2*n+2*a-ν ∧ 0 ≤ ν-q := by
  constructor <;> linarith

theorem weighted_moment {ι : Type} (s : Finset ι) (a w : ι → ℝ) {P : ℝ}
    (h : ∀ i ∈ s, (w i)^2 ≤ P) :
    ∑ i ∈ s, (a i*w i)^2 ≤ P*∑ i ∈ s, (a i)^2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (h i hi) (sq_nonneg _)

theorem projection_off {a b c H h m g n ν C E z p ξ : ℝ}
    (hpath : c+2*a+4*b-2*h ≤ C+m+a+n+2*(4*b-ν)-(4*b-z))
    (hrow : m ≤ ν-g)
    (hoff : C+n ≤ ν+E)
    (hcap : z ≤ c+2*p+ξ+2*h)
    (henv : h+p/2+ξ/4 ≤ H) :
    0 ≤ E-g-a+4*H := by linarith

theorem original_comparison {a g : ℝ} :
    max a (2*a-g/2) - a = max 0 (a-g/2) := by
  by_cases h : a ≤ 2*a-g/2
  · rw [max_eq_right h, max_eq_right (by linarith : 0 ≤ a-g/2)]
    ring
  · rw [max_eq_left (le_of_not_ge h), max_eq_left (by linarith : a-g/2 ≤ 0)]
    ring

theorem early_main {u v : ℝ} (hu : u ≤ 52) (hv : v ≤ 88) :
    36-54+u+v ≤ 122 := by linarith

theorem full_denominator {C l r s : ℝ}
    (hc : C ≤ 54) (hl : l ≤ C+70) (hr : r ≤ 88)
    (h : 124 ≤ 18+(l+r)/2) (f : l ≤ C+52+s) (g : s ≤ 18) :
    C = 54 ∧ l = 124 ∧ r = 88 ∧ s = 18 := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem moment_flat (a : ℝ) :
    18*a + 18*(1-a) = 18 ∧ 4*(18/2:ℝ) = 2*18 := by
  constructor <;> ring

theorem repeated_lift {j k t s p q x y : ℤ}
    (rep : s*k-j=t*p) (eqn : s*x-t*y=q*j)
    (h : ∃ a b : ℤ, a*s+b*t=1) : t ∣ x-q*k := by
  obtain ⟨a,b,hb⟩ := h
  refine ⟨a*(y-q*p)+b*(x-q*k), ?_⟩
  calc
    x-q*k = (a*s+b*t)*(x-q*k) := by rw [hb,one_mul]
    _ = t*(a*(y-q*p)+b*(x-q*k)) +
        a*((s*x-t*y-q*j)-q*(s*k-j-t*p)) := by ring
    _ = _ := by rw [rep,eqn]; ring

#print axioms residual_identity
#print axioms quotient_error
#print axioms bounded_lift
#print axioms projection_budget
#print axioms energy_split
#print axioms small_modes
#print axioms weighted_moment
#print axioms projection_off
#print axioms original_comparison
#print axioms early_main
#print axioms full_denominator
#print axioms moment_flat
#print axioms repeated_lift

end PrimeWindowRefinement
