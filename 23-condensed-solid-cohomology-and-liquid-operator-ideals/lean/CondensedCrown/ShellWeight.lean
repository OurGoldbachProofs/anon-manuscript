import CondensedCrown.ShellLine

noncomputable section
open Finset Module Matrix CondensedZenith.Fake CondensedDeep.Grass
open scoped Classical
namespace CondensedCrown.Shell

def rate (b r : ℕ) : ℝ := (r:ℝ)^2/2-b*(r:ℝ)
def gain (q b l : ℕ) : ℝ := (q:ℝ)^(rate b l-(l:ℝ)/2)

variable {q b r l : ℕ}
lemma gap (hq : 5 ≤ q) (hr : r < b) :
    0 < (q:ℝ)^b-(q:ℝ)^r ∧ (q:ℝ)^b ≤ (q:ℝ)^((1:ℝ)/2)*((q:ℝ)^b-(q:ℝ)^r) := by
  have h : 5 ≤ (q:ℝ) := by exact_mod_cast hq
  have h' := pow_le_pow_right₀ (show 1 ≤ (q:ℝ) by linarith) hr
  rw [pow_succ] at h'
  have ha : 2 ≤ (q:ℝ)^((1:ℝ)/2) := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have ht := mul_le_mul_of_nonneg_left h (show 0 ≤ (q:ℝ)^r by positivity)
  have hh : 0 < (q:ℝ)^r := by positivity
  have hg : 0 < (q:ℝ)^b-(q:ℝ)^r := by linarith
  exact ⟨hg,by linarith only [ht,h',hh,mul_le_mul_of_nonneg_right ha hg.le]⟩

lemma bounds (hq : 5 ≤ q) (hr : r ≤ b) :
    gain q b r ≤ |weight q b r| ∧ |weight q b r| ≤ (q:ℝ) ^ rate b r := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  induction r with
  | zero => simp [weight,gain,rate]
  | succ r ih =>
    obtain ⟨hl,hu⟩ := ih (by omega)
    obtain ⟨hg,hh⟩ := gap hq hr
    rw [weight,prod_range_succ,abs_mul,abs_div,abs_neg,abs_of_pos hg,
      abs_of_pos (by positivity : 0 < (q:ℝ)^r)]
    rw [← weight]
    constructor
    · refine le_trans ?_ (mul_le_mul hl (div_le_div_of_nonneg_left
        (show 0 ≤ (q:ℝ)^r by positivity) hg (sub_le_self _ (by positivity)))
        (by positivity) (abs_nonneg _))
      rw [gain,gain,← Real.rpow_natCast (q:ℝ) r,← Real.rpow_natCast (q:ℝ) b,
        ← Real.rpow_sub hp,← Real.rpow_add hp]
      exact le_of_eq (congrArg ((q:ℝ)^·) (by unfold rate; push_cast; ring))
    · have hz : (q:ℝ)^r / ((q:ℝ)^b-(q:ℝ)^r) ≤
          (q:ℝ)^r / (q:ℝ)^b * (q:ℝ)^((1:ℝ)/2) := by
        rw [div_le_iff₀ hg,mul_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left hh (by positivity)
      refine (mul_le_mul hu hz (by positivity) (by positivity)).trans_eq ?_
      rw [← Real.rpow_natCast (q:ℝ) r,← Real.rpow_natCast (q:ℝ) b,
        ← Real.rpow_sub hp,← Real.rpow_add hp,← Real.rpow_add hp]
      exact congrArg ((q:ℝ)^·) (by unfold rate; push_cast; ring)

lemma decay (hs : 4*l ≤ 3*b) :
    (r:ℝ) * (l + (b:ℝ) - r) + rate b r * (7/4) ≤ 0 := by
  have ht : 4*(l:ℝ) ≤ 3*b := by exact_mod_cast hs
  unfold rate
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) r),sq_nonneg (r:ℝ)]

end CondensedCrown.Shell
