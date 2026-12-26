import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ReciprocalSlice

/-- The quadratic term for a list of nonnegative increments. -/
noncomputable def second (xs : List ℝ) : ℝ := (xs.sum ^ 2 + (xs.map (fun x => x ^ 2)).sum) / 2

theorem second_cons (x : ℝ) (xs : List ℝ) :
    second (x :: xs) = second xs + x * (x + xs.sum) := by
  simp only [second, List.map_cons, List.sum_cons]
  ring

theorem second_bounds (xs : List ℝ) (h : ∀ y ∈ xs, 0 ≤ y) :
    0 ≤ second xs ∧ second xs ≤ xs.sum ^ 2 := by
  induction xs with
  | nil => norm_num [second]
  | cons x xs ih =>
    rw [second_cons, List.sum_cons]
    have hx := h x (List.mem_cons_self ..)
    have hr : ∀ y ∈ xs, 0 ≤ y := fun y hy => h y (List.mem_cons_of_mem _ hy)
    have ht := List.sum_nonneg hr
    obtain ⟨lo, hi⟩ := ih hr
    exact ⟨add_nonneg lo (mul_nonneg hx (add_nonneg hx ht)),
      by nlinarith only [hi, mul_nonneg hx ht]⟩

theorem bracket (xs : List ℝ) (h : ∀ y ∈ xs, 0 ≤ y) :
    1 - xs.sum + second xs - xs.sum ^ 3 ≤ (xs.map (fun y => (1+y)⁻¹)).prod ∧
    (xs.map (fun y => (1+y)⁻¹)).prod ≤ 1 - xs.sum + second xs := by
  induction xs with
  | nil => norm_num [second]
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons, second_cons, List.sum_cons]
    have hx := h x (List.mem_cons_self ..)
    have hr : ∀ y ∈ xs, 0 ≤ y := fun y hy => h y (List.mem_cons_of_mem _ hy)
    have ht := List.sum_nonneg hr
    obtain ⟨lo, hi⟩ := ih hr
    have hs := second_bounds xs hr
    have hp : 0 < 1 + x := by linarith
    rw [le_inv_mul_iff₀ hp, inv_mul_le_iff₀ hp]
    constructor
    · apply le_trans _ lo
      have hb := mul_le_mul_of_nonneg_left (second_bounds (x :: xs) h).2 hx
      rw [second_cons, List.sum_cons] at hb
      nlinarith only [hb, mul_nonneg hx (pow_nonneg (add_nonneg hx ht) 3),
        mul_nonneg hx (mul_nonneg hx ht), mul_nonneg hx (sq_nonneg xs.sum)]
    · apply le_trans hi
      nlinarith only [mul_nonneg hx hs.1, mul_nonneg (sq_nonneg x) (add_nonneg hx ht)]

theorem cross_moment {k m c h : ℝ} (hk : 1 < k)
    (hs : k*m + k*(k-1)*c = h^2) :
    c = (h^2 - k*m)/(k*(k-1)) := by
  have hp : 0 < k*(k-1) := mul_pos (by linarith) (by linarith)
  rw [eq_div_iff hp.ne']
  linarith

end ReciprocalSlice

#print axioms ReciprocalSlice.second_cons
#print axioms ReciprocalSlice.second_bounds
#print axioms ReciprocalSlice.bracket
#print axioms ReciprocalSlice.cross_moment
