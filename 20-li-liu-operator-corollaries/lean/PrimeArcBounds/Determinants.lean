module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section
namespace PrimeArcBounds

/-- A congruence at a vertex is a line in the denominator-numerator plane. -/
def OnLine (p c q h : ℤ) : Prop := p ∣ h - c*q

theorem line_determinant {p c q h q' h' : ℤ}
    (a : OnLine p c q h) (b : OnLine p c q' h') :
    p ∣ h*q' - h'*q := by
  obtain ⟨u, hu⟩ := a
  obtain ⟨v, hv⟩ := b
  refine ⟨u*q' - v*q, ?_⟩
  rw [show h = p*u+c*q by linarith, show h' = p*v+c*q' by linarith]
  ring

theorem unique_line {p c d q h : ℤ} (a : OnLine p c q h) (b : OnLine p d q h)
    (inv : ∃ i j : ℤ, i*q+j*p = 1) : p ∣ c-d := by
  obtain ⟨i, j, hij⟩ := inv
  obtain ⟨u, hu⟩ := a
  obtain ⟨v, hv⟩ := b
  refine ⟨i*(v-u)+j*(c-d), ?_⟩
  calc
    c-d = (c-d)*(i*q+j*p) := by rw [hij, mul_one]
    _ = i*((h-d*q)-(h-c*q)) + p*j*(c-d) := by ring
    _ = _ := by rw [hu,hv]; ring

theorem edge_line {s t q h g j i k : ℤ} (inv : i*s+k*t = 1)
    (edge : s*h - t*g = q*j) : OnLine t (i*j) q h := by
  refine ⟨k*h + i*g, ?_⟩
  calc
    h-i*j*q = (i*s+k*t)*h-i*(q*j) := by rw [inv]; ring
    _ = _ := by rw [← edge]; ring

theorem product_divisor {p q K i j : ℤ}
    (h : i*p + j*q = 1) (a : p ∣ K) (b : q ∣ K) : p*q ∣ K := by
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := b
  refine ⟨i*v+j*u,?_⟩
  calc
    K = (i*p+j*q)*K := by rw [h, one_mul]
    _ = i*p*(q*v)+j*q*(p*u) := by rw [← hv,← hu]; ring
    _ = _ := by ring

theorem path_determinant {U V U' V' x y q j j' : ℤ}
    (h : U*x-V*y=q*j) (h' : U'*x-V'*y=q*j') :
    (U*V'-U'*V)*x = q*(j*V'-j'*V) := by
  calc
    _ = (U*x-V*y)*V'-(U'*x-V'*y)*V := by ring
    _ = _ := by rw [h,h']; ring

theorem fixed_label_divisor {U U' p f f' q K : ℤ}
    (eq : K = U*(p*f')-U'*(p*f))
    (co : ∃ i j : ℤ, i*p+j*q=1) (h : q ∣ K) : p*q ∣ K := by
  obtain ⟨i,j,hij⟩ := co
  apply product_divisor hij _ h
  exact ⟨U*f'-U'*f, by rw [eq]; ring⟩

theorem shear_determinant (a b c d u v : ℝ) :
    (a*d-c*b)*u = (a*u-b*v)*d-(c*u-d*v)*b := by ring

/-- The second moment of the number of marked rows on each line.
The diagonal is kept in the first term. -/
theorem pair_count {ι κ : Type*} (rows : Finset ι) (lines : Finset κ)
    (a : ι → κ → ℝ) {B : ℝ}
    (diag : ∀ i ∈ rows, ∀ j ∈ lines, a i j ^ 2 = a i j)
    (common : ∀ i ∈ rows, ∀ k ∈ rows, i ≠ k →
      (∑ j ∈ lines, a i j * a k j) ≤ B) (hb : 0 ≤ B) :
    (∑ i ∈ rows, ∑ j ∈ lines, a i j)^2 ≤
      (lines.card : ℝ) * ((∑ i ∈ rows, ∑ j ∈ lines, a i j) + rows.card^2*B) := by
  classical
  have row (i : ι) (hi : i ∈ rows) :
      (∑ k ∈ rows, ∑ j ∈ lines, a i j * a k j) ≤
      (∑ j ∈ lines, a i j) + rows.card*B := by
    calc
      _ ≤ ∑ k ∈ rows, ((if k = i then ∑ j ∈ lines, a i j else 0) + B) := by
        apply Finset.sum_le_sum
        intro k hk
        by_cases hki : k = i
        · subst k
          simp only [↓reduceIte]
          have he : (∑ j ∈ lines, a i j * a i j) = ∑ j ∈ lines, a i j :=
            Finset.sum_congr rfl (fun j hj => by rw [← sq, diag i hi j hj])
          exact he.le.trans (le_add_of_nonneg_right hb)
        · simpa only [hki, ↓reduceIte, zero_add] using common i hi k hk (Ne.symm hki)
      _ = _ := by rw [Finset.sum_add_distrib]; simp [hi]
  have sumEq : (∑ j ∈ lines, (∑ i ∈ rows, a i j)^2) =
      ∑ i ∈ rows, ∑ k ∈ rows, ∑ j ∈ lines, a i j * a k j := by
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have s := Finset.sum_le_sum row
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← sq] at s
  have c := Finset.sum_mul_sq_le_sq_mul_sq lines (fun _ => (1:ℝ))
    (fun j => ∑ i ∈ rows, a i j)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at c
  rw [Finset.sum_comm, sumEq] at c
  exact c.trans (mul_le_mul_of_nonneg_left s (Nat.cast_nonneg _))

#print axioms line_determinant
#print axioms unique_line
#print axioms edge_line
#print axioms product_divisor
#print axioms path_determinant
#print axioms fixed_label_divisor
#print axioms shear_determinant
#print axioms pair_count
end PrimeArcBounds
