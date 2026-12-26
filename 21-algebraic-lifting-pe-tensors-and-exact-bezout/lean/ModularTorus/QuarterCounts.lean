import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ModularTorus.QuarterCounts

def twoSteps (n : ℕ) : ℕ :=
  16 * (n.choose 4 - (n - 4))

def target (n : ℕ) : ℕ :=
  1 + n*3 + n.choose 2*9 + n.choose 3*27 + n.choose 4*81

/-- There are m parameters and only m-1 rows. -/
def outside (m i : ℕ) : ℕ :=
  if i = 0 then 1 else if m ≤ i+1 then 4^m else
    4^i * (m.choose i - (if i = 4 then m-4 else 0))

def split (m a b : ℕ) : ℕ :=
  outside m 4 + 3 * outside m 3 + (a - 4) * outside m 2 +
    (b - a) * outside m 1 + (64 - b)

theorem inner_plane :
    4 + 2*4 + (12-3) = (21 : ℕ) ∧
    4 + 2*4 + (12-3)*4 + (16-12) = (52 : ℕ) := by decide

theorem full_row_boundary :
    outside 3 2 = 64 ∧ split 3 24 40 = 1752 ∧ split 3 21 52 = 1728 := by decide

theorem all_splits (m : ℕ) (hl : 3 ≤ m) (hu : m ≤ 6) :
    split m 24 40 ≤ target (m+3) ∧ split m 21 52 ≤ target (m+3) := by
  have hc : m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
  rcases hc with rfl | rfl | rfl | rfl <;> decide

theorem unrestricted_section (n : ℕ) (h : 5 ≤ n) (hu : n ≤ 9) :
    twoSteps (n+2) ≤ target n := by
  have hc : n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide

theorem polynomial_tail (u : ℕ) :
    let n := 10 + u
    64 * ((n+1)*n*(n-1)*(n-2)) ≤
      24 + 72*n + 108*n*(n-1) + 108*n*(n-1)*(n-2) +
        81*n*(n-1)*(n-2)*(n-3) + 24*64*(n-3) := by
  dsimp
  have h1 : 10 + u - 1 = 9 + u := by omega
  have h2 : 10 + u - 2 = 8 + u := by omega
  have h3 : 10 + u - 3 = 7 + u := by omega
  rw [h1, h2, h3]
  apply Nat.le.intro (k := 336 + 8882*u + 3439*u^2 + 430*u^3 + 17*u^4)
  ring

end ModularTorus.QuarterCounts
