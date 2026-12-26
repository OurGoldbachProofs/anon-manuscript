import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TensorRigidity.SuccessiveSections

def fourth (n : ℕ) : ℕ :=
  72*n + 108*n*(n-1) + 108*n*(n-1)*(n-2) + 81*n*(n-1)*(n-2)*(n-3)

def compression (n : ℕ) : ℕ := 64*(n+1)*n*(n-1)*(n-2)

def third (n : ℕ) : ℕ :=
  18*n + 27*n*(n-1) + 27*n*(n-1)*(n-2)

def lowerCompression (n : ℕ) : ℕ := 16*(n+1)*n*(n-1)

theorem large (n : ℕ) (h : 11 ≤ n) : compression n ≤ fourth n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have h1 : 11+k-1 = 10+k := by omega
  have h2 : 11+k-2 = 9+k := by omega
  have h3 : 11+k-3 = 8+k := by omega
  unfold compression fourth
  rw [h1,h2,h3]
  have eq : 72*(11+k) + 108*(11+k)*(10+k) + 108*(11+k)*(10+k)*(9+k)
      + 81*(11+k)*(10+k)*(9+k)*(8+k) =
      64*(11+k+1)*(11+k)*(10+k)*(9+k) +
        (17*k^4+498*k^3+4831*k^2+15582*k+792) := by ring
  rw [eq]
  exact Nat.le_add_right _ _

def excess (n : ℕ) : ℕ := compression n - fourth n
def saving (n : ℕ) : ℕ := third n - lowerCompression n

theorem short_table :
    (excess 5 = 24*180 ∧ saving 5 = 6*55) ∧
    (excess 6 = 24*332 ∧ saving 6 = 6*133) ∧
    (excess 7 = 24*490 ∧ saving 7 = 6*259) ∧
    (excess 8 = 24*606 ∧ saving 8 = 6*444) ∧
    (excess 9 = 24*615 ∧ saving 9 = 6*699) ∧
    (excess 10 = 24*435 ∧ saving 10 = 6*1035) := by decide +kernel

theorem offset (m b : ℕ) (hm : 5 ≤ m) (hb : 1 ≤ b) (hn : 7 ≤ m+b) :
    excess m ≤ 12 * saving m * b := by
  by_cases h : 11 ≤ m
  · have h0 : excess m = 0 := Nat.sub_eq_zero_of_le (large m h)
    rw [h0]
    exact Nat.zero_le _
  have hm' : m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 := by omega
  rcases hm' with h'|h'|h'|h'|h'|h' <;> subst m
  · exact Nat.le_trans (m := 12*saving 5*2) (by decide)
      (Nat.mul_le_mul_left _ (by omega))
  · exact Nat.le_trans (m := 12*saving 6*1) (by decide) (Nat.mul_le_mul_left _ hb)
  · exact Nat.le_trans (m := 12*saving 7*1) (by decide) (Nat.mul_le_mul_left _ hb)
  · exact Nat.le_trans (m := 12*saving 8*1) (by decide) (Nat.mul_le_mul_left _ hb)
  · exact Nat.le_trans (m := 12*saving 9*1) (by decide) (Nat.mul_le_mul_left _ hb)
  · exact Nat.le_trans (m := 12*saving 10*1) (by decide) (Nat.mul_le_mul_left _ hb)

def corrections (n : ℕ) : List ℕ → ℕ
  | [] => 0
  | m :: ms => 12 * saving m * (n-m) + corrections n ms

theorem all_offsets (n : ℕ) (blocks : List ℕ) (hn : 7 ≤ n)
    (h : ∀ m ∈ blocks, 5 ≤ m ∧ m < n) :
    (blocks.map excess).sum ≤ corrections n blocks := by
  induction blocks with
  | nil => exact Nat.le_refl 0
  | cons m ms ih =>
    obtain ⟨hm,hmn⟩ := h m (by simp)
    have hs := offset m (n-m) hm (by omega) (by omega)
    exact Nat.add_le_add hs (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

end TensorRigidity.SuccessiveSections
