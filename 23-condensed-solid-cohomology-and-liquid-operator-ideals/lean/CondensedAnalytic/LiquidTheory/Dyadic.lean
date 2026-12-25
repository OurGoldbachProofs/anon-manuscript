import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Ring.Abs

/-! Integer division along a binary tree. All errors are uniform in the
level and the (unbounded) input integer. -/
namespace CondensedAnalytic.LiquidTheory.Dyadic

def scale : ℕ → ℕ
  | 0 => 1
  | n + 1 => 2 * scale (n / 2)
termination_by i => i

lemma width (n : ℕ) : n + 1 < 2 * scale n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [scale]; decide
    | succ m =>
      have hm := ih (m / 2) (by omega)
      rw [scale]
      omega

lemma left (n : ℕ) : scale (2*n+1) = 2 * scale n := by
  rw [scale, show 2*n / 2 = n by omega]

lemma right (n : ℕ) : scale (2*n+2) = 2 * scale n := by
  rw [show 2*n+2 = (2*n+1)+1 by rfl, scale, show (2*n+1)/2 = n by omega]

def trunc (n : ℕ) (x : ℤ) : ℤ :=
  if 0 ≤ x then x / (scale n : ℤ) else -((-x) / (scale n : ℤ))

lemma start (x : ℤ) : trunc 0 x = x := by simp [trunc, scale]
lemma zero (n : ℕ) : trunc n 0 = 0 := by simp [trunc]

lemma cutoff (n : ℕ) (x : ℤ) (h : 2 * x.natAbs ≤ n) : trunc n x = 0 := by
  have hm := width n
  unfold trunc
  split
  · exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
  · rw [Int.ediv_eq_zero_of_lt (by omega) (by omega), neg_zero]

lemma scale_pos (n : ℕ) : 0 < (scale n : ℤ) := by
  have := width n
  omega

lemma residual (n : ℕ) (x : ℤ) :
    |(scale n : ℤ) * trunc n x - x| ≤ (scale n : ℤ) := by
  have hp := scale_pos n
  rw [trunc, abs_le]
  split
  · have h := Int.emod_add_mul_ediv x (scale n)
    have h₁ := Int.emod_nonneg x hp.ne'
    have h₂ := Int.emod_lt_of_pos x hp
    omega
  · rw [mul_neg]
    have h := Int.emod_add_mul_ediv (-x) (scale n)
    have h₁ := Int.emod_nonneg (-x) hp.ne'
    have h₂ := Int.emod_lt_of_pos (-x) hp
    omega

lemma add_defect (n : ℕ) (x y : ℤ) :
    |trunc n (x + y) - (trunc n x + trunc n y)| ≤ 3 := by
  have ha := abs_le.mp (residual n (x+y))
  have hb := abs_le.mp (residual n x)
  have hc := abs_le.mp (residual n y)
  apply le_of_mul_le_mul_left _ (scale_pos n)
  rw [← abs_of_pos (scale_pos n), ← abs_mul, abs_of_pos (scale_pos n), abs_le]
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,hc.1,hc.2]

lemma children (n : ℕ) (x : ℤ) :
    |trunc (2*n+1) x + trunc (2*n+2) x - trunc n x| ≤ 3 := by
  have ha := abs_le.mp (residual n x)
  have hb := abs_le.mp (residual (2*n+1) x)
  have hc := abs_le.mp (residual (2*n+2) x)
  rw [left, Nat.cast_mul, Nat.cast_ofNat] at hb
  rw [right, Nat.cast_mul, Nat.cast_ofNat] at hc
  apply le_of_mul_le_mul_left _ (scale_pos n)
  rw [← abs_of_pos (scale_pos n), ← abs_mul, abs_of_pos (scale_pos n), abs_le,
    mul_sub, mul_add]
  simp only [mul_assoc] at hb hc
  omega

lemma bit (n : ℕ) (b : Bool) :
    |trunc n (if b then 1 else 0)| ≤ 1 := by
  have hp := scale_pos n
  cases b
  · simp [zero]
  · by_cases h : (scale n : ℤ) = 1
    · simp [trunc, h]
    · simp [trunc, Int.ediv_eq_zero_of_lt (by decide : (0 : ℤ) ≤ 1)
        (show (1 : ℤ) < scale n by omega)]

end CondensedAnalytic.LiquidTheory.Dyadic
