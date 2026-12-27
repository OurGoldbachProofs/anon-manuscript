module
public import CubicTwistsAndSumOfTwoCubes.CtcInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace CubicTwistsAndSumOfTwoCubes



def first (r : ℚ) := r * (r^2+3) / (3*r^2+1)
def second (s : ℚ) := s * (s^2-9) / (9*(s^2-1))

lemma val_three : padicValRat 3 3 = 1 := by
  simpa using (padicValRat.self (p := 3) (by decide))

lemma val_nine : padicValRat 3 9 = 2 := by
  rw [show (9 : ℚ) = 3^2 by norm_num, padicValRat.pow]
  norm_num [show padicValRat 3 3 = 1 from val_three]

lemma val_sum {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : padicValRat 3 a ≠ padicValRat 3 b) : a+b ≠ 0 ∧ padicValRat 3 (a+b) = min (padicValRat 3 a) (padicValRat 3 b) := by
  have he : a+b ≠ 0 := by
    intro e
    apply h
    rw [show a = -b by linarith]
    exact padicValRat.neg _
  exact ⟨he, padicValRat.add_eq_min he ha hb h⟩

lemma first_val {r : ℚ} (hr : r ≠ 0) :
    first r ≠ 0 ∧ padicValRat 3 (first r) = padicValRat 3 r + min (2*padicValRat 3 r) 1 - min (1+2*padicValRat 3 r) 0 := by
  have v2 : padicValRat 3 (r^2) = 2 * padicValRat 3 r := by simp [padicValRat.pow]
  have v3 : padicValRat 3 (3*r^2) = 1+2*padicValRat 3 r := by
    rw [padicValRat.mul (show (3 : ℚ) ≠ 0 by decide) (pow_ne_zero _ hr)]
    exact congrArg₂ (· + ·) val_three v2
  have v1 : padicValRat 3 1 = 0 := padicValRat.one
  obtain ⟨ha,va⟩ := val_sum (pow_ne_zero 2 hr) (show (3 : ℚ) ≠ 0 by decide) (by
    rw [v2, val_three]; omega)
  obtain ⟨hb,vb⟩ := val_sum (mul_ne_zero (show (3 : ℚ) ≠ 0 by decide) (pow_ne_zero 2 hr))
    one_ne_zero (by rw [v3,v1]; omega)
  refine ⟨div_ne_zero (mul_ne_zero hr ha) hb, ?_⟩
  rw [first, padicValRat.div (mul_ne_zero hr ha) hb, padicValRat.mul hr ha]
  change padicValRat 3 r + padicValRat 3 (r^2+3) - padicValRat 3 (3*r^2+1) = _
  rw [va, vb, v2, v3, val_three, v1]

lemma first_unit {r : ℚ} (he : r^2 ≠ 1) : (first r)^2 ≠ 1 := by
  intro h
  have hd : 0 < 3*r^2+1 := by positivity
  have eq : (r^2-1)^3 = 0 := by
    unfold first at h
    field_simp at h
    grind +ring
  exact (pow_ne_zero 3 (sub_ne_zero.mpr he)) eq

lemma second_val {s : ℚ} (hs : s ≠ 0) (he : s^2 ≠ 1)
    (hv : padicValRat 3 s ≤ 0 ∨ 2 ≤ padicValRat 3 s) :
    second s ≠ 0 ∧ padicValRat 3 (second s) ≤ padicValRat 3 s ∧
    (0 < padicValRat 3 s → padicValRat 3 (second s) = padicValRat 3 s) ∧
    (padicValRat 3 s ≤ 0 → padicValRat 3 (second s) ≤ padicValRat 3 s - 2) := by
  have v2 : padicValRat 3 (s^2) = 2 * padicValRat 3 s := by simp [padicValRat.pow]
  have v9 : padicValRat 3 (-9) = 2 := (padicValRat.neg _).trans val_nine
  have v1 : padicValRat 3 (-1) = 0 := (padicValRat.neg _).trans padicValRat.one
  obtain ⟨ha,va⟩ := val_sum (pow_ne_zero 2 hs) (show (-9 : ℚ) ≠ 0 by decide) (by
    rw [v2, v9]; omega)
  have hb : s^2 + -1 ≠ 0 := by rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr he
  have vl : min (2*padicValRat 3 s) 0 ≤ padicValRat 3 (s^2 + -1) := by
    rw [← v2, ← v1]
    exact padicValRat.min_le_padicValRat_add hb
  have vg : 2 ≤ padicValRat 3 s → padicValRat 3 (s^2 + -1) = 0 := by
    intro h
    rw [(val_sum (pow_ne_zero 2 hs) (show (-1 : ℚ) ≠ 0 by decide) (by rw [v2,v1]; omega)).2,
      v2,v1]
    omega
  have vd : (9 : ℚ) ≠ 0 := by decide
  rw [second, sub_eq_add_neg, sub_eq_add_neg]
  refine ⟨div_ne_zero (mul_ne_zero hs ha) (mul_ne_zero vd hb), ?_⟩
  have e : padicValRat 3 (s * (s^2 + -9) / (9*(s^2 + -1))) =
      padicValRat 3 s + min (2*padicValRat 3 s) 2 - (2 + padicValRat 3 (s^2 + -1)) := by
    rw [padicValRat.div (mul_ne_zero hs ha) (mul_ne_zero vd hb), padicValRat.mul hs ha,
      padicValRat.mul vd hb]
    rw [va, v2, v9, val_nine]
  rw [e]
  omega

theorem escape_three {r : ℚ} (hr : r ≠ 0) (he : r^2 ≠ 1) :
    second (first r) ≠ 0 ∧ (second (first r))^2 ≠ 1 ∧
      (padicValRat 3 r).natAbs < (padicValRat 3 (second (first r))).natAbs := by
  obtain ⟨hs,vs⟩ := first_val hr
  obtain ⟨ht,_,vp,vn⟩ := second_val hs (first_unit he) (by omega)
  have inc : (padicValRat 3 r).natAbs < (padicValRat 3 (second (first r))).natAbs := by omega
  refine ⟨ht, ?_, inc⟩
  intro e
  have eq : padicValRat 3 (second (first r)^2) = 0 := by rw [e]; exact padicValRat.one
  rw [padicValRat.pow] at eq
  change (2 : ℕ) * padicValRat 3 (second (first r)) = (0 : ℤ) at eq
  omega

end CubicTwistsAndSumOfTwoCubes
