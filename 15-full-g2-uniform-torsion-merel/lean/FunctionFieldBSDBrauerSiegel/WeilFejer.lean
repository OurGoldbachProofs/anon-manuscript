module

public import FunctionFieldBSDBrauerSiegel.FunctionFieldInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

noncomputable section
namespace FunctionFieldBSDBrauerSiegel

open Finset

variable {d m : ℕ}

def triangle (m : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range m, ((m : ℝ) - (j + 1)) * f (j+1)

def fejerSquare (m : ℕ) (z : ℂ) : ℝ := ‖∑ j ∈ range m, z ^ j‖ ^ 2

theorem triangleStep (m : ℕ) (f : ℕ → ℝ) :
    triangle (m+1) f = triangle m f + ∑ j ∈ range m, f (j+1) := by
  unfold triangle
  rw [sum_range_succ, ← sum_add_distrib]
  push_cast
  simp only [sub_self, zero_mul, add_zero]
  apply sum_congr rfl
  intros
  ring

theorem fejerIdentity (m : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    fejerSquare m z = (m : ℝ) + 2 * triangle m (fun k => (z ^ k).re) := by
  induction m with
  | zero => simp [fejerSquare, triangle]
  | succ m ih =>
    have e : (∑ j ∈ range (m+1), z ^ j) = (∑ j ∈ range m, z ^ j) * z + 1 := by
      rw [sum_range_succ', sum_mul]
      simp only [pow_succ, pow_zero]
    have h : ((∑ j ∈ range m, z ^ j) * z).re =
        ∑ j ∈ range m, (z ^ (j+1)).re := by
      rw [sum_mul, Complex.re_sum]
      simp only [pow_succ]
    unfold fejerSquare at *
    rw [e, Complex.sq_norm, Complex.normSq_add, Complex.normSq_eq_norm_sq,
      norm_mul, hz, mul_one, ih, triangleStep]
    simp only [map_one, mul_one, h, Nat.cast_add, Nat.cast_one]
    ring

theorem fejerPositive (m : ℕ) (z : ℂ) : 0 ≤ fejerSquare m z := sq_nonneg _

theorem fejerPeak (m : ℕ) : fejerSquare m 1 = (m : ℝ)^2 := by
  simp [fejerSquare]

theorem triangleSum (S : Spectrum d) (m : ℕ) :
    (∑ i, triangle m (fun k => (S.z i ^ k).re)) = triangle m (moment S) := by
  unfold triangle moment
  rw [sum_comm]
  simp only [mul_sum]

theorem fejerRank (S : Spectrum d) (m : ℕ) :
    (central S : ℝ) * (m : ℝ)^2 ≤ (d : ℝ) * m + 2 * triangle m (moment S) := by
  calc
    _ = ∑ i, (if S.z i = 1 then (1 : ℝ) else 0) * (m : ℝ)^2 := by
      rw [← sum_mul, centralSum]
    _ ≤ ∑ i, fejerSquare m (S.z i) := by
      apply sum_le_sum
      intro i _
      split
      · rw [‹S.z i = 1›, fejerPeak, one_mul]
      · rw [zero_mul]
        exact fejerPositive _ _
    _ = _ := by
      simp_rw [fun i => fejerIdentity m (S.unit i)]
      rw [sum_add_distrib, ← mul_sum, triangleSum]
      simp

theorem triangleMonotone (m : ℕ) {f g : ℕ → ℝ}
    (h : ∀ k, 0 < k → k < m → f k ≤ g k) :
    triangle m f ≤ triangle m g := by
  apply sum_le_sum
  intro j hj
  have hj' := mem_range.mp hj
  have hn : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj'
  rcases (Nat.succ_le_of_lt hj').eq_or_lt with e | e
  · have : (j : ℝ) + 1 = m := by exact_mod_cast e
    rw [this, sub_self, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (h _ (Nat.succ_pos _) e) (sub_nonneg.mpr hn)

theorem triangleScale (m : ℕ) (a : ℝ) (f : ℕ → ℝ) :
    triangle m (fun k => a * f k) = a * triangle m f := by
  unfold triangle
  rw [mul_sum]
  apply sum_congr rfl
  intros
  ring

theorem triangleGeometric (m : ℕ) (x : ℝ) :
    (x-1)^2 * triangle m (fun k => x^k) = x * (x^m - 1 - m*(x-1)) := by
  induction m with
  | zero => simp [triangle]
  | succ m ih =>
    have e : triangle (m+1) (fun k => x^k) =
        x * triangle m (fun k => x^k) + m*x := by
      unfold triangle
      rw [sum_range_succ', mul_sum]
      push_cast
      congr 1
      · apply sum_congr rfl
        intro j _
        rw [pow_succ x (j+1)]
        ring
      · ring
    rw [e, pow_succ]
    push_cast
    linear_combination x * ih

theorem triangleEstimate (m : ℕ) {x : ℝ} (hx : 1 < x) :
    triangle m (fun k => x^k) ≤ x * x^m / (x-1)^2 := by
  rw [le_div_iff₀ (by positivity : 0 < (x-1)^2), mul_comm, triangleGeometric]
  gcongr
  have : 0 ≤ (m : ℝ) * (x - 1) := by positivity
  linarith

theorem traceCeiling (S : Spectrum d) {C x : ℝ} (hx : 1 < x) (hc : 0 ≤ C)
    (B : TraceBudget S C x) (m : ℕ) :
    (central S : ℝ) * (m : ℝ)^2 ≤ d * (m : ℝ) + slopeCost C x * x^m := by
  have h := triangleMonotone (f := moment S) (g := fun k => C*x^k) m
    (fun k hk _ => (le_abs_self _).trans (B k hk))
  rw [triangleScale] at h
  refine (fejerRank S m).trans (add_le_add_right ?_ _)
  calc
    _ ≤ 2 * (C * (x * x^m / (x-1)^2)) :=
      mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left
        (triangleEstimate m hx) hc)) (by norm_num)
    _ = _ := by unfold slopeCost; ring

#print axioms triangleStep
#print axioms fejerIdentity
#print axioms fejerPositive
#print axioms fejerPeak
#print axioms triangleSum
#print axioms fejerRank
#print axioms triangleMonotone
#print axioms triangleScale
#print axioms triangleGeometric
#print axioms triangleEstimate
#print axioms traceCeiling

end FunctionFieldBSDBrauerSiegel
