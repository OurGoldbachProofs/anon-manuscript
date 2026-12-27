import Mathlib
import OddCoveringSystemsDistortion.CoverSieve

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OddCoveringSystemsDistortion

theorem max_shells (f : ℕ → ℚ) (n : ℕ) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, f (max i j)) =
    ∑ k ∈ Finset.range n, (2 * (k : ℚ) + 1) * f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun k => (2 * (k : ℚ) + 1) * f k)]
    have h₁ : (∑ i ∈ Finset.range n, f (max i n)) = (n : ℚ) * f n := by
      apply Eq.trans (b := ∑ _ ∈ Finset.range n, f n)
      · exact Finset.sum_congr rfl fun i hi => by rw [max_eq_right (Finset.mem_range.mp hi).le]
      · simp
    have h₂ : (∑ j ∈ Finset.range (n+1), f (max n j)) = ((n : ℚ) + 1) * f n := by
      apply Eq.trans (b := ∑ _ ∈ Finset.range (n+1), f n)
      · exact Finset.sum_congr rfl fun j hj =>
          by rw [max_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
      · simp
    rw [h₂]
    simp_rw [Finset.sum_range_succ (fun j => f (max _ j))]
    rw [Finset.sum_add_distrib, ih, h₁]
    ring

theorem geometric_one {p : ℚ} (hp : 1 < p) (n : ℕ) :
    (∑ i ∈ Finset.range n, 1 / p ^ (i+1)) ≤ 1 / (p-1) := by
  have h₁ : 0 < p := by linarith
  have h₂ : 0 < p-1 := by linarith
  have he : (∑ i ∈ Finset.range n, 1 / p ^ (i+1)) + 1 / (p^n * (p-1)) = 1 / (p-1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih, add_assoc]
      congr 1
      rw [pow_succ]
      field_simp
      ring
  exact (le_add_of_nonneg_right (by positivity)).trans_eq he

theorem geometric_pair {p : ℚ} (hp : 1 < p) (n : ℕ) :
    (∑ i ∈ Finset.range n, (2 * (i : ℚ) + 3) * (1 / p ^ (i+1))) ≤
    (3*p - 1) / (p - 1)^2 := by
  have h₁ : 0 < p := by linarith
  have h₂ : 0 < p-1 := by linarith
  have h₃ : 0 < 3*p - 1 := by linarith
  have he : (∑ i ∈ Finset.range n, (2 * (i : ℚ) + 3) * (1 / p ^ (i+1))) +
      ((3*p - 1) / (p-1)^2 + 2 * n / (p-1)) / p^n = (3*p - 1) / (p-1)^2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_assoc]
      refine Eq.trans ?_ ih
      congr 1
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      field_simp
      ring
  exact (le_add_of_nonneg_right (by positivity)).trans_eq he

theorem pairFactor_upper {s : Stage} {t : List Stage} (hv : Valid (s :: t)) :
    pairFactor s ≤ 1 + (3 * (s.1 : ℚ) - 1) / ((1 - s.2.2) * ((s.1 : ℚ) - 1)^2) := by
  have hp : (1 : ℚ) < s.1 := by exact_mod_cast (valid_cons.mp hv).1.one_lt
  have hd : 0 < 1 - s.2.2 := by linarith [(valid_cons.mp hv).2.2.2.1]
  rw [pairFactor, max_shells, Finset.sum_range_succ']
  have he (i : ℕ) : (2 * (↑(i + 1 : ℕ) : ℚ) + 1) * capR s (i + 1) =
      1 / (1 - s.2.2) * ((2 * (i : ℚ) + 3) * (1 / (s.1 : ℚ) ^ (i+1))) := by
    rw [capR, ite_eq_right (Nat.succ_ne_zero _), Nat.cast_add, Nat.cast_one]
    ring
  simp_rw [he]
  rw [← Finset.mul_sum, add_comm, show capR s 0 = 1 by simp [capR]]
  simp only [Nat.cast_zero, mul_zero, zero_add, mul_one, add_le_add_iff_left]
  have h := mul_le_mul_of_nonneg_left (geometric_pair hp s.2.1) (show 0 ≤ 1 / (1 - s.2.2)
    from by positivity)
  apply h.trans_eq
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem stripSum_upper {s : Stage} {t : List Stage} (hv : Valid (s :: t)) :
    stripSum s ≤ 1 / ((s.1 : ℚ) - 1) :=
  geometric_one (by exact_mod_cast (valid_cons.mp hv).1.one_lt) _

theorem universal_second {L : List Class} {s : Stage} {t : List Stage}
    (hd : Distinct L) (hv : Valid (s :: t)) : stageMass L s t ≤
      pairBound t * (1 / (4 * s.2.2 * (1 - s.2.2) * ((s.1 : ℚ) - 1)^2)) := by
  obtain ⟨_,_,h₁,h₂,_⟩ := valid_cons.mp hv
  have h : 0 < 1 - s.2.2 := by linarith
  have hn : 0 ≤ stripSum s := Finset.sum_nonneg fun _ _ => by positivity
  apply (stage_second L hv).trans
  apply le_trans (mul_le_mul_of_nonneg_left ((second_moment hd hv).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn (stripSum_upper hv) 2)
      (pairBound_nonneg (valid_tail hv)))) (by positivity))
  apply le_of_eq
  simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow]
  ring

end OddCoveringSystemsDistortion

#print axioms OddCoveringSystemsDistortion.max_shells
#print axioms OddCoveringSystemsDistortion.geometric_one
#print axioms OddCoveringSystemsDistortion.geometric_pair
#print axioms OddCoveringSystemsDistortion.pairFactor_upper
#print axioms OddCoveringSystemsDistortion.stripSum_upper
#print axioms OddCoveringSystemsDistortion.universal_second
