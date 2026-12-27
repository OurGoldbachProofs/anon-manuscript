import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.BigOperators.Module
import Mathlib.NumberTheory.Harmonic.Bounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveCharacterSumsAndLinnik

noncomputable def triangleCos (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, ((n:ℝ)-i)*Real.cos ((i+1:ℝ)*x)

noncomputable def triangleSin (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, (((n:ℝ)-i)/(i+1))*Real.sin ((i+1:ℝ)*x)

theorem triangle_increment (n : ℕ) (x : ℝ) :
    triangleCos (n+1) x = triangleCos n x +
      ∑ i ∈ Finset.range (n+1), Real.cos ((i+1:ℝ)*x) := by
  unfold triangleCos
  rw [Finset.sum_range_succ, Finset.sum_range_succ (f := fun i => Real.cos ((i+1:ℝ)*x)),
    ← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring
  · push_cast
    ring

theorem cosine_reflect (n : ℕ) (x : ℝ) :
    (∑ i ∈ Finset.range n, Real.cos (i*x)) * Real.cos (n*x) +
    (∑ i ∈ Finset.range n, Real.sin (i*x)) * Real.sin (n*x) =
    ∑ i ∈ Finset.range n, Real.cos ((i+1:ℝ)*x) := by
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_range_reflect (fun i => Real.cos ((i+1:ℝ)*x))]
  apply Finset.sum_congr rfl
  intro i hi
  have e : ((↑(n-1-i):ℝ)+1)*x = (n:ℝ)*x - i*x := by
    have h := Finset.mem_range.mp hi
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    ring
  rw [e, Real.cos_sub]
  ring

theorem fejer_square (n : ℕ) (x : ℝ) :
    ((∑ i ∈ Finset.range (n+1), Real.cos (i*x))^2 +
    (∑ i ∈ Finset.range (n+1), Real.sin (i*x))^2) =
    (n:ℝ)+1+2*triangleCos n x := by
  induction n with
  | zero => simp [triangleCos]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (f := fun i => Real.sin (i*x)),
      triangle_increment, ← cosine_reflect]
    push_cast
    linarith only [ih, Real.sin_sq_add_cos_sq (((n:ℝ)+1)*x)]

theorem fejer_nonnegative (n : ℕ) (x : ℝ) :
    0 ≤ ((n:ℝ)+1)/2 + triangleCos n x := by
  linarith only [fejer_square n x, sq_nonneg (∑ i ∈ Finset.range (n+1), Real.cos (i*x)),
    sq_nonneg (∑ i ∈ Finset.range (n+1), Real.sin (i*x))]

theorem triangle_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (triangleSin n) (triangleCos n x) x := by
  unfold triangleSin triangleCos
  apply HasDerivAt.fun_sum
  intro i _
  have h := ((((hasDerivAt_id' x).const_mul ((i:ℝ)+1)).sin).const_mul
    (((n:ℝ)-i)/(i+1)))
  convert h using 1
  field_simp

theorem fejer_monotone (n : ℕ) :
    Monotone (fun x : ℝ => ((n:ℝ)+1)/2*x + triangleSin n x) := by
  apply monotone_of_hasDerivAt_nonneg (f' := fun x => ((n:ℝ)+1)/2 + triangleCos n x)
  · intro x
    simpa using (((hasDerivAt_id' x).const_mul (((n:ℝ)+1)/2)).fun_add (triangle_deriv n x))
  · exact fejer_nonnegative n

noncomputable def angleGrid (q i : ℕ) : ℝ := (i:ℝ) * (2*Real.pi/q)

theorem triangle_end (n q : ℕ) [NeZero q] : triangleSin n (angleGrid q q) = 0 := by
  have h : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  unfold triangleSin angleGrid
  rw [mul_div_cancel₀ _ h]
  apply Finset.sum_eq_zero
  intro i _
  rw [show ((i:ℝ)+1)*(2*Real.pi) = (↑((i+1)*2):ℝ)*Real.pi by push_cast; ring,
    Real.sin_nat_mul_pi, mul_zero]

theorem triangle_variation (n q : ℕ) [NeZero q] :
    ∑ i ∈ Finset.range q, |triangleSin n (angleGrid q (i+1)) - triangleSin n (angleGrid q i)| ≤
      ((n:ℝ)+1) * (2*Real.pi) := by
  have h : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have z : triangleSin n (angleGrid q 0) = 0 := by simp [angleGrid, triangleSin]
  let F := fun i => ((n:ℝ)+1)*angleGrid q i + triangleSin n (angleGrid q i)
  calc
    _ ≤ ∑ i ∈ Finset.range q, (F (i+1) - F i) := by
      apply Finset.sum_le_sum
      intro i _
      have hle : angleGrid q i ≤ angleGrid q (i+1) := by
        unfold angleGrid
        gcongr
        exact Nat.le_succ i
      have hm := fejer_monotone n hle
      dsimp only [F]
      apply abs_le.mpr
      constructor
      · linarith only [hm]
      · linarith only [mul_le_mul_of_nonneg_left hle (show 0 ≤ (n:ℝ)+1 by positivity)]
    _ = _ := by
      rw [Finset.sum_range_sub]
      dsimp only [F]
      rw [triangle_end, z, angleGrid, angleGrid, mul_div_cancel₀ _ h]
      simp

noncomputable def triangleMass (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, ((n:ℝ)-i)/(i+1)

theorem triangle_log (n : ℕ) :
    ((n:ℝ)+1) * (Real.log ((n:ℝ)+1) - 1) ≤ triangleMass n := by
  have h := log_add_one_le_harmonic n
  simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_add, Rat.cast_one, Rat.cast_natCast, Nat.cast_add,
    Nat.cast_one] at h
  have e : triangleMass n = ((n:ℝ)+1)*(∑ i ∈ Finset.range n, ((i:ℝ)+1)⁻¹) - n := by
    rw [triangleMass, Finset.mul_sum]
    have id (i : ℕ) : ((n:ℝ)-i)/(i+1) = ((n:ℝ)+1)*((i:ℝ)+1)⁻¹-1 := by
      field_simp
      ring
    simp_rw [id, Finset.sum_sub_distrib]
    simp
  rw [e]
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ (n:ℝ)+1 by positivity)]

end EffectiveCharacterSumsAndLinnik
