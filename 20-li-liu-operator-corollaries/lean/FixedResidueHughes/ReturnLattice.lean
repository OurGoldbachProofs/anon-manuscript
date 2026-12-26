import FixedResidueHughes.DualCongruences

namespace FixedResidueHughes

/-- The common residue leaves only one congruence on the primal box. -/
theorem primalReturn (q l m : ℤ) (B V Y I : Fin 4 → ℤ)
    (h : ∀ i, l = B i * I i) (k : ∀ i, q ∣ B i * V i - m)
    (r : q ∣ ∑ i, I i * Y i) : q ∣ l * (∑ i, V i * Y i) := by
  have e : l * (∑ i, V i * Y i) =
      (∑ i, (B i * V i - m) * (I i * Y i)) + m * (∑ i, I i * Y i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [h i]
    ring
  rw [e]
  exact dvd_add (Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (k i) _)
    (dvd_mul_of_dvd_right r _)

theorem privateModulus (q k c t a b : ℤ) (h : a*t + q*b = k*c^2) :
    q ∣ k*c^2-a*t := ⟨b, by linear_combination -h⟩

theorem scaledCongruence (q k c t a v : ℤ) (h : q ∣ k*c^2-a*v^2*t)
    (x : ℤ) (hx : q ∣ c-v*x) :
    q ∣ v^2*(k*x^2-a*t) := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨s,hs⟩ := hx
  use r-k*s*(c+v*x)
  linear_combination hr - k*(c+v*x)*hs

/-- Loss when a prime occurs in more than one denominator. -/
theorem sharedMultiplicity (n : ℕ) (h : 2 ≤ n) : 2*n ≤ 4*(n-1) := by omega

theorem returnExponents (D H V g f z : ℚ) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hz : z ≤ g+f) (h : D+3*H+max 0 ((3*D-V)/2) < V) :
    3*D+H-2*g-V-2*(D-H)+4*g+max 0 ((3*D-V)/2+z) ≤ 3*g+f := by
  rcases le_total 0 ((3*D-V)/2+z) with h₁|h₁
  · rw [max_eq_right h₁]
    linarith [le_max_right (0:ℚ) ((3*D-V)/2)]
  · rw [max_eq_left h₁]
    linarith [le_max_left (0:ℚ) ((3*D-V)/2)]

theorem singleReturn (D T V g : ℚ) (h : 2*D+2*T < V) :
    3*D+T-V-(D-T)+4*g < 4*g := by linarith

theorem twoReturn (D T V g f z : ℚ) (hz : z ≤ g+f) (hg : 0 ≤ g) (hf : 0 ≤ f)
    (h : 2*T < V) (hd : D < V) :
    D+T-V-(D-T)+2*g+max 0 ((D-V)/2+z) ≤ 3*g+f := by
  rcases le_total 0 ((D-V)/2+z) with i|i
  · rw [max_eq_right i]; linarith
  · rw [max_eq_left i]; linarith

theorem pairedBudget (s g f P Q : ℚ) (hg : 0 ≤ g) (hf : 0 ≤ f)
    (h : 8*s < 2*P+Q) :
    8*(s-g-f) < 2*(P-2*g-f)+(Q-3*g-f) := by linarith

end FixedResidueHughes
