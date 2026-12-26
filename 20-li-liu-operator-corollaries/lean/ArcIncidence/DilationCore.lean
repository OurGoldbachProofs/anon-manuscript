module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section
namespace ArcIncidence

/-- Multiplicity version of the projection estimate. -/
theorem image_count {ι : Type*} (s : Finset ι) (m : ι → ℝ) {K L : ℝ}
    (budget : ∑ i ∈ s, m i * (m i - K) ≤ L) :
    (∑ i ∈ s, m i)^2 ≤ (s.card : ℝ) * ((∑ i ∈ s, m i)*K + L) := by
  have hs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) m
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hs
  have hp : ∑ i ∈ s, m i ^ 2 ≤ (∑ i ∈ s, m i)*K + L := by
    simp_rw [mul_sub, ← sq] at budget
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at budget
    linarith
  exact hs.trans (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _))

/-- Only joint primitivity is needed for the two different label lengths. -/
theorem determinant_dvd {u v s l h k q j f i b c : ℤ}
    (bez : i*h+b*k+c*q=1)
    (one : u*h-v*k=q*j) (two : s*h-l*k=q*f) :
    q ∣ u*l-s*v := by
  refine ⟨i*(l*j-v*f)+b*(s*j-u*f)+c*(u*l-s*v), ?_⟩
  calc
    _ = (i*h+b*k+c*q)*(u*l-s*v) := by rw [bez, one_mul]
    _ = i*(l*(u*h-v*k)-v*(s*h-l*k))+b*(s*(u*h-v*k)-u*(s*h-l*k))+
        q*c*(u*l-s*v) := by ring
    _ = _ := by rw [one,two]; ring

theorem scaled_shear (U V u v x y : ℝ) :
    (U*v-u*V)*x = v*(U*x-V*y)-V*(u*x-v*y) ∧
    (U*v-u*V)*y = u*(U*x-V*y)-U*(u*x-v*y) := by
  constructor <;> ring

theorem route (s t l f x y z j k : ℝ) :
    (s*l)*x-(t*f)*z-(l*j+t*k)=l*(s*x-t*y-j)+t*(l*y-f*z-k) := by ring

/-- Fine cells, counted before collapsing repeated fractions. -/
theorem fine_grid {x a u r σ I c : ℝ}
    (gap : x < a) (mass : 1+x-u+a-σ-r ≤ I)
    (occ : 2*I ≤ c + max I (2*(I-a+σ)))
    (grid : c ≤ x+a-2*σ) : σ ≤ u-1+r := by
  rcases le_total I (2*(I-a+σ)) with h|h
  · rw [max_eq_right h] at occ
    linarith
  · rw [max_eq_left h] at occ
    linarith

/-- A coarse image whose fine preimages are separated has the stated cost. -/
theorem coarse_cs {n a b v u σ τ c I pairs : ℝ}
    (amp : b+v+τ ≤ σ) (count : I = n-b+a-v)
    (cells : c ≤ n+u-2*σ+τ) (cs : 2*I ≤ c+pairs) :
    n+2*a-u+τ ≤ pairs := by linarith

theorem row_budget {a u ρ W g Y w l n b τ : ℝ}
    (positive : 0 < a) (ac : 2*W-Y=a) (hg : W-g=a-u+ρ)
    (hb : 0 ≤ b) (ht : 0 ≤ τ) (sl : ρ < a) (sep : 2*a+ρ < W)
    (den : l ≤ w) (cap : w ≤ W) (grid : n ≤ w-g)
    (pairs : 2*a-u+τ ≤ -b+max 0 (l+w-Y)+n+max 0 (2*a-w)) :
    a-u+b+τ+(W-l)+(W-w) ≤ n ∧ b+τ+(W-l)+2*(W-w) ≤ ρ ∧ 2*a < l := by
  rcases le_total 0 (l+w-Y) with hl|hl <;> rcases le_total 0 (2*a-w) with hw|hw
  all_goals first | rw [max_eq_right hl] at pairs | rw [max_eq_left hl] at pairs
  all_goals first | rw [max_eq_right hw] at pairs | rw [max_eq_left hw] at pairs
  all_goals refine ⟨?_,?_,?_⟩ <;> linarith

/-- Return every surviving label to the *same* row. -/
theorem reattach {n a u ρ σ v b τ c : ℝ}
    (gap : ρ < u) (budget : a-u+b+τ ≤ n)
    (hb : 0 ≤ b) (ht : 0 ≤ τ) (gain : b+v+τ ≤ σ)
    (cs : 2*(n+a-v) ≤ c+max (n+a-v) (2*n))
    (grid : c ≤ 2*a-u+ρ-2*σ+τ) : b+v ≤ ρ ∧ σ ≤ ρ := by
  rcases le_total (n+a-v) (2*n) with h|h
  · rw [max_eq_right h] at cs
    exfalso; linarith
  · rw [max_eq_left h] at cs
    constructor <;> linarith

#print axioms image_count
#print axioms determinant_dvd
#print axioms scaled_shear
#print axioms route
#print axioms fine_grid
#print axioms coarse_cs
#print axioms row_budget
#print axioms reattach
end ArcIncidence
