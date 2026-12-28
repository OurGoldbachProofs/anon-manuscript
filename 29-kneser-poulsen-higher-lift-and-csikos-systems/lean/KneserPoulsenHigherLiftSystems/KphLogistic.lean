import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace KneserPoulsenHigherLiftSystems

namespace Soft

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E]
variable (a : ℝ) (w : ι → ℝ) (p v : ι → E)

def weight (x : E) (i : ι) := Real.exp (a*(‖x-p i‖^2 - w i))
def total (x : E) := ∑ i, weight a w p x i
def den (x : E) := 1 + total a w p x
def part (i : ι) (x : E) := weight a w p x i / den a w p x ^ 2
def shell (x : E) := total a w p x / den a w p x ^ 2

omit [Fintype ι] in
theorem weight_pos (x : E) (i : ι) : 0 < weight a w p x i := Real.exp_pos _
theorem total_nonneg (x : E) : 0 ≤ total a w p x :=
  Finset.sum_nonneg (fun _ _ => (weight_pos _ _ _ _ _).le)
theorem den_pos (x : E) : 0 < den a w p x :=
  add_pos_of_pos_of_nonneg one_pos (total_nonneg _ _ _ _)
theorem den_one (x : E) : 1 ≤ den a w p x :=
  le_add_of_nonneg_right (total_nonneg _ _ _ _)
theorem weight_le_total (x : E) (i : ι) : weight a w p x i ≤ total a w p x :=
  Finset.single_le_sum (f := weight a w p x)
    (fun _ _ => (weight_pos _ _ _ _ _).le) (Finset.mem_univ i)
theorem weight_le (x : E) (i : ι) : weight a w p x i ≤ den a w p x :=
  (weight_le_total a w p x i).trans (le_add_of_nonneg_left zero_le_one)

theorem den_cont : Continuous (den a w p) := by
  unfold den total weight
  fun_prop

theorem part_cont (i : ι) : Continuous (part a w p i) :=
  (show Continuous (fun x => weight a w p x i) by unfold weight; fun_prop).div
    ((den_cont a w p).pow 2) (fun x => (pow_pos (den_pos a w p x) _).ne')

theorem parts (x : E) : ∑ i, part a w p i x = shell a w p x := by
  unfold part shell total
  rw [Finset.sum_div]

theorem part_pos (i : ι) (x : E) : 0 < part a w p i x :=
  div_pos (weight_pos _ _ _ _ _) (pow_pos (den_pos _ _ _ _) _)

theorem part_limit (i : ι) (x : E) :
    ‖part a w p i (x+p i)‖ ≤ Real.exp (|a| *w i) * Real.exp (-|a| *‖x‖^2) := by
  rw [Real.norm_eq_abs,abs_of_pos (part_pos _ _ _ _ _),← Real.exp_add]
  have h := den_pos a w p (x+p i)
  have hu := weight_le a w p (x+p i) i
  have hw : weight a w p (x+p i) i = Real.exp (a*(‖x‖^2-w i)) := by
    simp [weight]
  unfold part
  rcases le_total 0 a with hp | hp
  · rw [abs_of_nonneg hp,show a*w i + -a*‖x‖^2 = -(a*(‖x‖^2-w i)) by ring,Real.exp_neg,
      ← hw,← one_div]
    apply (div_le_div_iff₀ (pow_pos h _) (weight_pos _ _ _ _ _)).mpr
    rw [one_mul,← sq]
    exact pow_le_pow_left₀ (weight_pos _ _ _ _ _).le hu 2
  · rw [abs_of_nonpos hp,show -a*w i + - -a*‖x‖^2 = a*(‖x‖^2-w i) by ring,← hw]
    exact div_le_self (weight_pos _ _ _ _ _).le (one_le_pow₀ (den_one _ _ _ _))

variable [InnerProductSpace ℝ E]

def term (i j : ι) (y : E) :=
  (-4*a) * part a w p i y * (weight a w p y j / den a w p y) *
    inner ℝ (y-p j) (v i-v j)

def rate (i : ι) (y : E) := ∑ j, term a w p v i j y

theorem rate_cont (i : ι) : Continuous (rate a w p v i) := by
  apply continuous_finsetSum
  intro j _
  have h : Continuous (fun y => weight a w p y j / den a w p y) :=
    Continuous.div (show Continuous (fun y => weight a w p y j) by unfold weight; fun_prop) (den_cont a w p) (fun _ => (den_pos _ _ _ _).ne')
  unfold term
  exact ((continuous_const.mul (part_cont _ _ _ _)).mul h).mul (by fun_prop)

theorem pair (i j : ι) (y : E) :
    term a w p v i j y + term a w p v j i y =
    (-4*a) * part a w p i y * (weight a w p y j / den a w p y) *
      inner ℝ (p i-p j) (v i-v j) := by
  unfold term part
  rw [← neg_sub (v i) (v j),inner_neg_right,inner_sub_left,inner_sub_left,inner_sub_left]
  ring

theorem signed (y : E) (hc : ∀ i j, inner ℝ (p i-p j) (v i-v j) ≤ 0) :
    0 ≤ a * ∑ i, rate a w p v i y := by
  unfold rate
  have he : ∑ i, ∑ j, (term a w p v i j y + term a w p v j i y) =
      2*(∑ i, ∑ j, term a w p v i j y) := by
    simp only [Finset.sum_add_distrib]
    rw [two_mul,Finset.sum_comm (f := fun i j => term a w p v j i y)]
  suffices h : 0 ≤ a * (∑ i, ∑ j, (term a w p v i j y + term a w p v j i y)) by
    rw [he] at h
    linarith only [h]
  simp only [Finset.mul_sum]
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  rw [pair]
  have hp := part_pos a w p i y
  have hq := div_pos (weight_pos a w p y j) (den_pos a w p y)
  linarith only [mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg (sq_nonneg a) hp.le) hq.le) (hc i j)]

variable {z : ℝ → ι → E} {t : ℝ}

theorem part_deriv (hz : ∀ i, HasDerivAt (fun r => z r i) (v i) t) (i : ι) (x : E) :
    HasDerivAt (fun r => part a w (z r) i (x+z r i))
      (rate a w (z t) v i (x+z t i)) t := by
  let y := x + z t i
  let D := den a w (z t) y
  let f (j : ι) (r : ℝ) := weight a w (z r) (x+z r i) j
  let g (j : ι) := weight a w (z t) y j * (a*(2*inner ℝ (y-z t j) (v i-v j)))
  have hd (j : ι) : HasDerivAt (f j) (g j) t :=
    ((((((hz i).const_add x).sub (hz j)).norm_sq).sub_const (w j)).const_mul a).exp
  have hden := (HasDerivAt.fun_sum (u := Finset.univ) (A := f) (A' := g)
    (fun j _ => hd j)).const_add 1
  have hr := (hasDerivAt_const t (Real.exp (a*(‖x‖^2 - w i)))).div (hden.fun_pow 2)
    (pow_pos (den_pos a w (z t) y) 2).ne'
  have he : (fun r => part a w (z r) i (x+z r i)) =
      (fun r => Real.exp (a*(‖x‖^2-w i)) / (1 + ∑ j, f j r)^2) := by
    funext r
    simp only [part,den,total,f,weight,add_sub_cancel_right]
  rw [he]
  convert hr using 1
  change (∑ j, term a w (z t) v i j y) = (0 * D^2 -
    Real.exp (a*(‖x‖^2 - w i))*((↑(2:ℕ):ℝ)*D^(2-1:ℕ)*(∑ j, g j))) / (D^2)^2
  rw [zero_mul,zero_sub,Finset.mul_sum,Finset.mul_sum,← Finset.sum_neg_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  have hw : weight a w (z t) y i = Real.exp (a*(‖x‖^2-w i)) := by simp [weight,y]
  unfold term part g D
  rw [hw]
  have h := den_pos a w (z t) y
  push_cast
  field_simp
  ring

end Soft

end KneserPoulsenHigherLiftSystems
