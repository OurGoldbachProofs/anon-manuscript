import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TensorRigidity.DifferencePairs

def cap (n : ℤ) := 1 + 3*(n*(n-1)/2)

/-- D denotes the number of differences, L the bound on low differences. -/
theorem pair_budget (n N a l L D : ℤ) (hn : 7 ≤ n) (hs : 8 ≤ N)
    (ha : a ≤ n+1) (hl : l ≤ L)
    (h : N*N ≤ (N-a)*min (6*n+1) l + a*l + 8*(D-l))
    (hb : 6*n+1 ≤ L) :
    N*N ≤ (N-(n+1))*(6*n+1) + 8*D + (n-7)*L := by
  by_cases he : l ≤ 6*n+1
  · rw [min_eq_right he] at h
    linarith [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hs),
      mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hn)]
  · have e : 6*n+1 ≤ l := by omega
    rw [min_eq_left e] at h
    linarith [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hn),
      mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr e)]

theorem strict_table (n : ℕ) (hn : 7 ≤ n) (hu : n ≤ 11) :
    let m := cap n + 1
    let t : ℤ := n
    (m-(t+1))*(6*t+1) + 8*2^n + (t-7)*cap t < m*m ∧
      6*t+1 ≤ cap t := by
  have : n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl <;> decide

theorem binary_endpoint (n : ℕ) (N : ℤ) (hn : 7 ≤ n) (hu : n ≤ 11)
    (h : N*N ≤ (N-((n:ℤ)+1))*(6*n+1) + 8*2^n + ((n:ℤ)-7)*cap n) :
    N ≤ cap n := by
  obtain ⟨h1,h2⟩ := strict_table n hn hu
  by_contra hc
  have hm : cap n + 1 ≤ N := by omega
  have ht : 0 ≤ N + (cap n+1) - (6*(n:ℤ)+1) := by omega
  linarith [mul_nonneg (sub_nonneg.mpr hm) ht]

theorem compressed_cost (s i : ℕ) (hs : 3 ≤ s) (hu : s ≤ 5)
    (hi : i ≤ s) (hj : i ≤ 4) :
    s ≤ 1 + (s-i)*(4-i) + 2*(i-2) := by
  have hv : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases hv with rfl|rfl|rfl|rfl|rfl <;> omega

theorem cubic_intersection : (10*10-4*20)*3 = 60 ∧ 60 < 1+8*10 := by decide

end TensorRigidity.DifferencePairs
