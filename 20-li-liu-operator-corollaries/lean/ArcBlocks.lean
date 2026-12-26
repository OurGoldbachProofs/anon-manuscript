import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ArcBlocks

theorem difference (x y u v : ℝ) :
    (x+u)*(y+v)+(x-u)*(y-v)-2*x*y = 2*u*v := by ring

theorem quadratures (x y u v : ℝ) :
    (x*u+y*v)^2+(x*v-y*u)^2=(x^2+y^2)*(u^2+v^2) := by ring

theorem fourPointAverage (a b c d : ℝ) :
    4*(a*b+c*d)^2 ≤ 2*((a+c)^2+(b+d)^2)^2 +
    2*((a-c)^2+(b-d)^2)^2 := by
  have h := sq_nonneg (a-b)
  have k := sq_nonneg (c-d)
  have h' := sq_nonneg (a+b)
  have k' := sq_nonneg (c+d)
  have p := mul_nonneg (add_nonneg h k) (add_nonneg h' k')
  nlinarith only [p, sq_nonneg (a^2+b^2+c^2+d^2), sq_nonneg (a*c+b*d)]

theorem rowObstruction (a b c : ℝ) :
    (a+b-2*c)^2 ≤ 6*(a^2+b^2+c^2) := by
  nlinarith only [sq_nonneg (a-b), sq_nonneg (2*a+c), sq_nonneg (2*b+c)]

theorem weightedEnergy (s : Finset ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ s, f i)^2 ≤ s.card * ∑ i ∈ s, (f i)^2 := by
  simpa using s.sum_mul_sq_le_sq_mul_sq (fun _ => (1:ℝ)) f

theorem multisetBound (A S : ℝ) (k : ℕ) (hk : k ≠ 0)
    (ha : 0 ≤ A)
    (h : S^(2*k) ≤ (4:ℝ)^k * A^(2*k)) : S ≤ 2*A := by
  by_contra! h'
  have ht := pow_lt_pow_left₀ h' (by positivity) (show 2*k ≠ 0 by omega)
  rw [mul_pow, pow_mul (2:ℝ), show (2:ℝ)^2=4 by norm_num] at ht
  exact (not_le.mpr ht) h

theorem absorb (S A D B : ℝ) (k : ℕ) (ha : 0 < A) (hb : 0 ≤ B)
    (hs : 0 ≤ S) (hu : S ≤ 2*A)
    (h : A^(k+1) ≤ A^k*D+B*S^k) : A ≤ D+B*2^k := by
  have h' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hu k) hb
  rw [mul_pow] at h'
  rw [pow_succ] at h
  apply le_of_mul_le_mul_left _ (pow_pos ha k)
  linarith

theorem pointwiseGap (l : ℝ) (hl : 12 ≤ l) :
    21/20*(l/2+2) < (4/25)/2*l^2 := by
  nlinarith only [hl, sq_nonneg (l-12)]

theorem shortRadius (h x : ℝ) (hh : h ≤ x/10) :
    x+h ≤ (21/20)^2*x ∨ x < 0 := by
  by_cases hx : 0 ≤ x
  · left; linarith
  · exact Or.inr (lt_of_not_ge hx)

end ArcBlocks

#print axioms ArcBlocks.difference
#print axioms ArcBlocks.quadratures
#print axioms ArcBlocks.fourPointAverage
#print axioms ArcBlocks.rowObstruction
#print axioms ArcBlocks.weightedEnergy
#print axioms ArcBlocks.multisetBound
#print axioms ArcBlocks.absorb
#print axioms ArcBlocks.pointwiseGap
#print axioms ArcBlocks.shortRadius
