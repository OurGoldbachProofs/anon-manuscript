import CondensedApex.ProjectionCost
import CondensedDeep.IdentityDegree

/-! Balancing the cost of the random table and the exact error.
The continuous maximum occurs at l/r = 10/11. -/

noncomputable section
namespace CondensedApex.Projection
open CondensedDeep

def depth (r l : ℕ) := (l*(2*r-l)-l*l)/3

def width (r : ℕ) := (50*r^2)/33+r+5

def leadingFactor (r : ℕ) := 8*((r:ℝ)^2+3)

lemma leadingFactor_pos (r : ℕ) : 0 < leadingFactor r := by
  unfold leadingFactor
  positivity

variable {r l : ℕ}

lemma balance (hl : l ≤ r) : 3 * depth r l + l*l ≤ l*(2*r-l) := by
  have : l*l ≤ l*(2*r-l) := Nat.mul_le_mul_left _ (by omega)
  unfold depth
  omega

theorem degree (hl : l ≤ r) :
    2*((l*(2*r-l):ℕ):ℝ) - depth r l + 1 + Degree.expon l 0 0 ≤ width r := by
  have hq : (l:ℝ) ≤ r := by exact_mod_cast hl
  have h₁ : l*(2*r-l) ≤ 3*depth r l + l*l + 2 := by unfold depth; omega
  have h₂ : 50*r^2 ≤ 33*(50*r^2/33)+32 := by omega
  have h₃ : ((l*(2*r-l):ℕ):ℝ) ≤ 3*depth r l + (l:ℝ)*l + 2 := by exact_mod_cast h₁
  have h₄ : 50*(r:ℝ)^2 ≤ 33*((50*r^2/33:ℕ):ℝ)+32 := by exact_mod_cast h₂
  unfold Degree.expon width
  rw [Nat.cast_mul,Nat.cast_sub (by omega : l ≤ 2*r)] at h₃ ⊢
  push_cast at h₃ ⊢
  linarith only [h₃,h₄,hq,sq_nonneg (11*(l:ℝ)-10*(r:ℝ)),Nat.cast_nonneg (α := ℝ) r]

lemma rate_bound {q : ℝ} (hq : 1 ≤ q) (hl : l ≤ r) {n : ℝ} (hn : 0 ≤ n) :
    rate (q^depth r l) (q^(l*(2*r-l))) (q^(l*l)) n ((l:ℝ)*(↑(2*r-l:ℕ))*q+2) ≤
      4*(q^(l*(2*r-l))/q^depth r l*n*((r:ℝ)^2+3)*q) := by
  have hp : 0 < q := zero_lt_one.trans_le hq
  have h : (q^depth r l)^2*q^(l*l) ≤ q^(l*(2*r-l))/q^depth r l := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [← pow_mul,← pow_add,← pow_add]
    exact pow_le_pow_right₀ hq (by have hh := balance hl; omega)
  have he : (l:ℝ)*(↑(2*r-l:ℕ)) ≤ (r:ℝ)^2 := by
    rw [Nat.cast_sub (by omega : l ≤ 2*r)]
    push_cast
    linarith only [sq_nonneg ((r:ℝ)-l)]
  unfold rate
  refine mul_le_mul_of_nonneg_left
    ((add_le_add_left (mul_le_mul_of_nonneg_right h hn) _).trans ?_) (by norm_num)
  calc
    _ = (q^(l*(2*r-l))/q^depth r l*n) * ((l:ℝ)*(↑(2*r-l:ℕ))*q+3) := by ring
    _ ≤ _ := by
      rw [mul_assoc _ ((r:ℝ)^2+3)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [hq,mul_le_mul_of_nonneg_right he hp.le]

theorem price_bound {q : ℝ} (hq : 1 ≤ q) (hl : l ≤ r)
    {n h : ℝ} (hn : 0 ≤ n) (hh : h ≤ 2*q^(l*(2*r-l))) :
    h * (Layers.size q l 0 0 *
      rate (q^depth r l) (q^(l*(2*r-l))) (q^(l*l)) n ((l:ℝ)*(↑(2*r-l:ℕ))*q+2)) ≤
        leadingFactor r * n * q^width r := by
  have hp : 0 < q := zero_lt_one.trans_le hq
  rw [Degree.size_exact hp (Nat.zero_le l)]
  apply le_trans (mul_le_mul_of_nonneg_right hh (by unfold rate; positivity))
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (rate_bound hq hl hn) (by positivity)) (by positivity))
  calc
    _ = leadingFactor r * n * q^(2*((l*(2*r-l):ℕ):ℝ) - depth r l + 1 + Degree.expon l 0 0) := by
      rw [Real.rpow_add hp,Real.rpow_add hp,Real.rpow_sub hp,Real.rpow_one,Real.rpow_natCast,
        mul_comm (2:ℝ) ((l*(2*r-l):ℕ):ℝ),Real.rpow_natCast_mul hp.le,Real.rpow_two]
      unfold leadingFactor
      ring
    _ ≤ _ := by
      rw [← Real.rpow_natCast q (width r)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq (degree hl))
        (mul_nonneg (leadingFactor_pos r).le hn)

end CondensedApex.Projection
