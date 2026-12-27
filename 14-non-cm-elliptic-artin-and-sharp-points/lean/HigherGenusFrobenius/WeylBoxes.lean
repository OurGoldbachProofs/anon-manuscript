import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace HigherGenusFrobenius.WeylBoxes

/-- Character polynomials in the coordinate 2 cos θ. -/
def row (n : ℕ) (x : ℝ) : ℝ :=
  match n with
  | 0 => 1
  | 1 => x
  | n+2 => x * row (n+1) x - row n x

theorem row_angles (n : ℕ) (t : ℝ) :
    row n (2*Real.cos t) * Real.sin t = Real.sin (((n:ℝ)+1)*t) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [row]
  | one =>
    norm_num [row]
    rw [Real.sin_two_mul]
    ring
  | more n h k =>
    rw [row, sub_mul, mul_assoc, k, h]
    push_cast
    generalize hx : ((n:ℝ) + 1 + 1)*t = x
    rw [show ((n:ℝ)+1)*t = x-t by rw [← hx]; ring,
        show ((n:ℝ)+2+1)*t = x+t by rw [← hx]; ring,
        Real.sin_add, Real.sin_sub]
    ring

theorem at_identity (n : ℕ) : row n 2 = (n:ℝ)+1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [row]
  | one => norm_num [row]
  | more n h k =>
    rw [row, k, h]
    push_cast
    ring

def altTwo (m n : ℕ) (x y : ℝ) :=
  row m x * row n y - row n x * row m y

def altThree (m n k : ℕ) (x y z : ℝ) :=
  row m x * altTwo n k y z - row n x * altTwo m k y z + row k x * altTwo m n y z

theorem rank_two (x y : ℝ) :
    altTwo 1 0 x y = x-y ∧
    altTwo 2 0 x y = (x-y)*(x+y) ∧
    altTwo 2 1 x y = (x-y)*(x*y+1) ∧
    altTwo 3 0 x y = (x-y)*(x^2+x*y+y^2-2) := by
  simp only [altTwo, row]
  exact ⟨by ring, by ring, by ring, by ring⟩

theorem rank_three (x y z : ℝ) :
    altThree 2 1 0 x y z = (x-y)*(x-z)*(y-z) ∧
    altThree 3 1 0 x y z = (x-y)*(x-z)*(y-z)*(x+y+z) ∧
    altThree 3 2 0 x y z = (x-y)*(x-z)*(y-z)*(x*y+x*z+y*z+2) ∧
    altThree 3 2 1 x y z = (x-y)*(x-z)*(y-z)*(x*y*z+x+y+z) := by
  simp only [altThree, altTwo, row]
  exact ⟨by ring, by ring, by ring, by ring⟩

def dimTwo (a b : ℕ) : ℚ :=
  ((a:ℚ)-b+1)*(b+1)*(a+2)*(a+b+3)/6

theorem dimension_product (a b : ℕ) :
    6 * dimTwo a b =
      ((a:ℚ)+2)*(b+1)*(((a:ℚ)+2)^2-((b:ℚ)+1)^2) := by
  unfold dimTwo
  ring

theorem small_dimensions :
    dimTwo 0 0 = 1 ∧ dimTwo 1 0 = 4 ∧ dimTwo 1 1 = 5 ∧ dimTwo 2 0 = 10 := by
  norm_num [dimTwo]

theorem square_split (x y : ℝ) :
    (x+y)^2 = 1 + (x*y+1) + (x^2+x*y+y^2-2) := by ring

theorem square_three (x y z : ℝ) :
    (x+y+z)^2 = 1 + (x*y+x*z+y*z+2) +
      (x^2+y^2+z^2+x*y+x*z+y*z-3) := by ring

noncomputable def bump (a t : ℝ) := (1 - (t-a)^2/16)^2

theorem bump_positive (a t : ℝ) : 0 ≤ bump a t := sq_nonneg _

theorem bump_inner (a t : ℝ) (h : |t-a| ≤ 1) : 225/256 ≤ bump a t := by
  have hs : (t-a)^2 ≤ 1 := by nlinarith only [sq_abs (t-a), h, abs_nonneg (t-a)]
  unfold bump
  nlinarith only [hs, sq_nonneg ((t-a)^2 - 1)]

noncomputable def boxTwo (a b x y : ℝ) :=
  (256/225)^2 * (bump a x*bump b y + bump a y*bump b x)

theorem box_two_major (a b x y : ℝ) (hx : |x-a| ≤ 1) (hy : |y-b| ≤ 1) :
    1 ≤ boxTwo a b x y := by
  have h := mul_le_mul (bump_inner a x hx) (bump_inner b y hy)
    (by norm_num) (bump_positive a x)
  unfold boxTwo
  linarith only [h, mul_nonneg (bump_positive a y) (bump_positive b x)]

noncomputable def boxThree (a b c x y z : ℝ) :=
  (256/225) * (bump a x*boxTwo b c y z + bump a y*boxTwo b c x z +
               bump a z*boxTwo b c x y)

theorem box_two_nonneg (a b x y : ℝ) : 0 ≤ boxTwo a b x y :=
  mul_nonneg (sq_nonneg _) (add_nonneg
    (mul_nonneg (bump_positive a x) (bump_positive b y))
    (mul_nonneg (bump_positive a y) (bump_positive b x)))

theorem box_three_major (a b c x y z : ℝ) (hx : |x-a| ≤ 1) (hy : |y-b| ≤ 1)
    (hz : |z-c| ≤ 1) : 1 ≤ boxThree a b c x y z := by
  have h := mul_le_mul (bump_inner a x hx) (box_two_major b c y z hy hz)
    (by norm_num) (bump_positive a x)
  unfold boxThree
  linarith only [h, mul_nonneg (bump_positive a y) (box_two_nonneg b c x z),
    mul_nonneg (bump_positive a z) (box_two_nonneg b c x y)]

end HigherGenusFrobenius.WeylBoxes
