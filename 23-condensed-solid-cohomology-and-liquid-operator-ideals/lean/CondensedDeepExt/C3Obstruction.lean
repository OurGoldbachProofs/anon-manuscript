import CondensedDeepExt.C3LayerBudget

noncomputable section
open Finset
namespace CondensedDeepExt.C3Obstruction

def Bounds (q : ℕ) (z : ℕ → ℕ → ℝ) : Prop :=
  1/4 ≤ z 36 36 ∧ ∀ l ≤ 36, ∀ t ≤ l,
    if l < 31 ∨ 31 < l-t then z l t = 0
    else |z l t| ≤ 1000000 * (q:ℝ)^((l-t)*31-(l-t)*(l-t+1)/2 : ℕ)

def Witness (q : ℕ) (z : ℕ → ℕ → ℝ) : Prop :=
  Bounds q z ∧ ∀ (c d : ℕ → ℕ → ℝ), C3Flag.Transfers q 36 c d →
    (∑ l ∈ range 37, ∑ t ∈ range (l+1), c l t * z l t) = z 36 36

variable {l t m q : ℕ} {z c d : ℕ → ℕ → ℝ} {B : ℝ}

lemma valuation (hm : m ≤ 31) :
    (((m*31-m*(m+1)/2:ℕ):ℝ)) = (m:ℝ)*31-(m:ℝ)*(m+1)/2 := by
  have ht := Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one m)
  have h : m*(m+1) ≤ m*62 := Nat.mul_le_mul_left m (by omega)
  rw [Nat.cast_sub (show m*(m+1)/2 ≤ m*31 by omega),Nat.cast_mul,Nat.cast_ofNat]
  have hv : (2:ℝ)*((m*(m+1)/2:ℕ):ℝ) = m*(m+1) := by exact_mod_cast ht
  linarith only [hv]

lemma integer_gap (m : ℕ) : 0 ≤ ((m:ℝ)-11)*(2*m-23) := by
  by_cases h : m ≤ 11
  · have hm : (m:ℝ) ≤ 11 := by exact_mod_cast h
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · have hm : 12 ≤ (m:ℝ) := by exact_mod_cast (show 12 ≤ m by omega)
    exact mul_nonneg (by linarith) (by linarith)

/-- Uniform degree lower bound on the support of the witness. -/
theorem degree_gap (hl : l ≤ 36) (ht : t ≤ l) (hl' : 31 ≤ l) (hm : l-t ≤ 31) :
    (((l-t)*31-(l-t)*(l-t+1)/2:ℕ):ℝ) + 6101/3 ≤
      2*(l:ℝ)*(72-l)-(7/18:ℝ)*t*(72-2*l+t) := by
  have h₁ : 31 ≤ (l:ℝ) := by exact_mod_cast hl'
  have h₂ : (l:ℝ) ≤ 36 := by exact_mod_cast hl
  have h₃ := mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ 41-(l:ℝ) by linarith)
  have h₄ := integer_gap (l-t)
  rw [valuation hm,Nat.cast_sub ht]
  rw [Nat.cast_sub ht] at h₄
  linarith only [h₃,h₄]

lemma scalar_bound {x y a : ℝ} {e u : ℕ} (hu : (u:ℝ)+14 ≤ 6101/3) (hq : 11 ≤ q)
    (ha : (e:ℝ) + 6101/3 ≤ a) (hx : (q:ℝ)^a * |x| ≤ B * (q:ℝ)^u)
    (hy : |y| ≤ 1000000 * (q:ℝ)^e) :
    (q:ℝ)^14 * (x*y) ≤ 1000000 * B := by
  have h : 1 ≤ (q:ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have h₀ := zero_lt_one.trans_le h
  have he : (q:ℝ)^(u+14+e) ≤ (q:ℝ)^a := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le h ?_
    push_cast
    linarith only [ha,hu]
  have hh : (q:ℝ)^(u+14+e) * |x| ≤ B * (q:ℝ)^u :=
    (mul_le_mul_of_nonneg_right he (abs_nonneg _)).trans hx
  apply le_of_mul_le_mul_right _ (pow_pos h₀ u)
  calc
    _ ≤ (q:ℝ)^14 * (|x| * (1000000*(q:ℝ)^e)) * (q:ℝ)^u := by
      have hxy : x*y ≤ |x| * (1000000*(q:ℝ)^e) := by
        refine (le_abs_self (x*y)).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxy (by positivity))
        (by positivity)
    _ = 1000000 * ((q:ℝ)^(u+14+e) * |x|) := by
      rw [pow_add, pow_add]
      ring
    _ ≤ 1000000 * (B * (q:ℝ)^u) := mul_le_mul_of_nonneg_left hh (by norm_num)
    _ = _ := by rw [mul_assoc]

theorem bound (hq : 11 ≤ q) (hw : Witness q z)
    (hB : 0 ≤ B) (h : C3Flag.Transfers q 36 c d)
    (hc : ∀ l : ℕ, l ≤ 36 → ∀ t ≤ l,
      (q:ℝ)^(2*(l:ℝ)*(72-l)-(7/18:ℝ)*t*(72-2*l+t)) * |c l t| ≤ B * (q:ℝ)^2019) :
    (q:ℝ)^14 ≤ 5476000000 * B := by
  have hlt (l : ℕ) (hl : l ≤ 36) (t : ℕ) (ht : t ≤ l) :
      (q:ℝ)^14 * (c l t*z l t) ≤ 1000000 * B := by
    have e := hw.1.2 l hl t ht
    split at e
    · rw [e,mul_zero,mul_zero]; positivity
    · exact scalar_bound (u := 2019) (by norm_num) hq (degree_gap hl ht (by omega) (by omega)) (hc l hl t ht) e
  have e : (q:ℝ)^14 * (1/4) ≤ 37 * (37 * (1000000*B)) := by
    refine (mul_le_mul_of_nonneg_left hw.1.1 (by positivity)).trans ?_
    rw [← hw.2 c d h,mul_sum]
    calc
      _ ≤ ∑ _l ∈ range 37, 37 * (1000000 * B) := by
        refine sum_le_sum fun l hl => ?_
        have hl' : l ≤ 36 := Nat.le_of_lt_succ (mem_range.mp hl)
        rw [mul_sum]
        refine (sum_le_sum (fun t ht => hlt l hl' t (Nat.le_of_lt_succ (mem_range.mp ht)))).trans ?_
        rw [sum_const, card_range, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show l+1 ≤ 37 by omega))
          (by positivity)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_ofNat]
  linarith only [e]

theorem obstruction (h : ∀ q : ℕ, Nat.Prime q → 11 ≤ q → ∃ z, Witness q z) :
    ¬ C3Fixed.Certificate := by
  rintro ⟨B,hB,hc⟩
  obtain ⟨m,hm⟩ := exists_nat_gt (5476000000 * B)
  obtain ⟨q,hq,hp⟩ := Nat.exists_infinite_primes (m+11)
  have h₁ : 11 ≤ q := by omega
  obtain ⟨c,d,hd,hg⟩ := hc q h₁
  obtain ⟨z,hz⟩ := h q hp h₁
  have h₂ : (m:ℝ) ≤ (q:ℝ)^14 := by
    exact_mod_cast (show m ≤ q^14 from
      (show m ≤ q by omega).trans (Nat.le_self_pow (by decide) q))
  exact hm.not_ge (h₂.trans (bound h₁ hz hB hd hg))

end CondensedDeepExt.C3Obstruction
