import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace FactorWindows

/-- A fee on a triple can be used at most eight times in the fourth layer. -/
theorem recycle {ι : Type} (T : Finset ι) (p : ι → ℝ) (d : ι → ℕ)
    (hp : ∀ i ∈ T, 0 ≤ p i) (hd : ∀ i ∈ T, d i ≤ 8) :
    ∑ i ∈ T, (d i : ℝ)*p i/8 ≤ ∑ i ∈ T, p i := by
  refine Finset.sum_le_sum fun i hi => ?_
  have h : (d i : ℝ) ≤ 8 := by exact_mod_cast hd i hi
  linarith only [mul_le_mul_of_nonneg_right h (hp i hi)]

theorem six (J K F R : ℚ) (h : J+F ≤ 15) (hF : 0 ≤ F)
    (hK : 10-R ≤ K) : 1-6+J-K+F/3 ≤ R := by linarith

theorem seven (J K F : ℚ) (hj : J ≤ 21) (hk : 20 ≤ K) (hf : K+F ≤ 35) :
    1-7+J-K+F/3 ≤ 0 := by linarith

theorem eight (J K F : ℚ) (hj : J ≤ 28) (hk : 35 ≤ K) (hf : F ≤ 35) :
    1-8+J-K+F/3 ≤ 0 := by linarith

theorem tail (s : ℕ) (hs : 9 ≤ s) (ht : s ≤ 11) :
    3*(1+s.choose 2) + s.choose 4 ≤ 3*(s+s.choose 3) := by
  interval_cases s <;> decide

theorem five (F K R M : ℝ) (h : 6-2*(K+R)-(M-1)*R ≤ F) :
    1-5+(10-K-R)-K-F ≤ M*R := by linarith

/-- With four long edges through one vertex the other four vertices form a simplex. -/
theorem starSize (a p : ℝ) : 2-p-4*(2-a-p)=3*p+4*a-6 := by ring

theorem starPrice (d p q : ℝ) :
    -(1-(5+d)+(6+3*d-p)-(4+3*d-2*p+q))=2+d-p+q := by ring

theorem pairCharge (a x y p : ℝ) (ha : a < 1)
    (hx : 2-a ≤ p+x) (hy : 2-a ≤ p+y) : 2-x-y < 2*p := by linarith

theorem meanSquareGain (t : ℝ) :
    (1+2*t)*(1-t)^2 ≤ 1 + 2*t^3 := by
  nlinarith only [sq_nonneg t]

theorem reciprocalGain (t : ℝ) (ht : t < 1) :
    1+2*t ≤ 1/(1-t)^2 := by
  rw [le_div_iff₀ (by positivity : 0 < (1-t)^2)]
  nlinarith only [mul_le_mul_of_nonneg_right ht.le (sq_nonneg t),sq_nonneg t]

theorem markedFactor (s : ℕ) (hs : 2 ≤ s) :
    1-(s : ℝ) + (s : ℝ)*(((s : ℝ)-1)/s) = 0 := by
  have h : (s : ℝ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  rw [mul_div_cancel₀ _ h]
  ring

theorem comparison (p h g c S P G C w e : ℝ)
    (short : p=h-g+c) (long : P=S-G+C) (divisors : h-w*S=e) :
    p=w*P-(g-w*G)+(c-w*C)+e := by
  rw [short,long,← divisors]
  ring

theorem gap (a x : ℚ) :
    (1-a ≤ x ∧ x < a/2) ↔ (1-a ≤ x ∧ 1-a/2 < 1-x) := by
  constructor <;> rintro ⟨h,g⟩ <;> exact ⟨h,by linarith⟩

end FactorWindows

#print axioms FactorWindows.recycle
#print axioms FactorWindows.six
#print axioms FactorWindows.seven
#print axioms FactorWindows.eight
#print axioms FactorWindows.tail
#print axioms FactorWindows.five
#print axioms FactorWindows.starSize
#print axioms FactorWindows.starPrice
#print axioms FactorWindows.pairCharge
#print axioms FactorWindows.meanSquareGain
#print axioms FactorWindows.reciprocalGain
#print axioms FactorWindows.markedFactor
#print axioms FactorWindows.comparison
#print axioms FactorWindows.gap
