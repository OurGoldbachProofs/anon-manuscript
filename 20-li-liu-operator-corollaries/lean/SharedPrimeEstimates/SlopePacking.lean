module
public import DualRowWalk

@[expose] public section
namespace SharedPrimeEstimates

/-- Divisibility of a row once its rational approximation is exact. -/
theorem hit_divisor {n d a k : ℤ} (exactHit : a*n=k*d)
    (cop : ∃ u v : ℤ, u*n+v*d=1) : d ∣ a := by
  obtain ⟨u,v,hu⟩ := cop
  refine ⟨u*k+v*a,?_⟩
  calc
    _ = a*(u*n+v*d) := by rw [hu,mul_one]
    _ = u*(a*n)+d*(v*a) := by ring
    _ = _ := by rw [exactHit]; ring

theorem rational_spacing {a b c d : ℤ} (h : a*d ≠ c*b) :
    1 ≤ |a*d-c*b| := by
  have ht := abs_pos.mpr (sub_ne_zero.mpr h)
  omega

/-- Count by large denominators on the entire set of rows for a fixed difference. -/
theorem sparse_fractions {S B A H d : ℝ}
    (wide : 3*S < d) (cap : d ≤ 4*S) (merge : H+7*S < A+B) :
    max 0 (2*d+H-A-B)+A-d < A-3*S := by
  rcases max_choice 0 (2*d+H-A-B) with h|h <;> rw [h] <;> linarith

theorem remaining_spacing {A B H S u v : ℝ}
    (big : H+7*S < A+B) (hs : 0 < S) (hu : u ≤ 3*S) (hv : v ≤ 3*S) :
    H-A-B < -(u+v) := by linarith

theorem discard_pairs {A H S t : ℝ} (tiny : t < A-4*S) :
    S+H+t < (A-2*S)+(H-S) := by linarith

theorem improved_block {S B H K : ℝ} (depth : K < H+B-6*S)
    (noise : 5*S < B) :
    max (K+2*S-H-B) (S-B) < -4*S := by
  apply max_lt <;> linarith

theorem shared_slope {h F G xi n e : ℝ}
    (hp : 0 < h)
    (one : |h*F-xi-n| ≤ e) (two : |h*G-xi-n| ≤ e) :
    |F-G| ≤ 2*e/h := by
  apply (le_div_iff₀ hp).mpr
  have heq : |F-G| * h = |(F-G)*h| := by rw [abs_mul,abs_of_pos hp]
  rw [heq]
  rw [abs_le] at one two ⊢
  constructor <;> linarith

theorem iteration_count {S B : ℝ} (good : 6*S < B) :
    0 < B-6*S ∧ 3*S < B-3*S := by constructor <;> linarith

theorem output_depth {D m e : ℝ} (low : 9*D/20 ≤ m)
    (high : 2*m ≤ D+4) (he : 0 < e) (cost : 2*e < D-30) :
    let K := min m (D-14-e)
    8 < m ∧ 12 < D-m ∧ 4 < K ∧ K+14 < D := by
  dsimp
  have hu := min_le_right m (D-14-e)
  rcases min_choice m (D-14-e) with h|h <;> rw [h] at hu ⊢ <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

#print axioms hit_divisor
#print axioms rational_spacing
#print axioms sparse_fractions
#print axioms remaining_spacing
#print axioms discard_pairs
#print axioms improved_block
#print axioms shared_slope
#print axioms iteration_count
#print axioms output_depth

end SharedPrimeEstimates
