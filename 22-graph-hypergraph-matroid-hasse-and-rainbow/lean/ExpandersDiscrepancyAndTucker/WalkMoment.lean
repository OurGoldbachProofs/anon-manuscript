module
public import ExpandersDiscrepancyAndTucker.WalkTilt

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
open Finset
namespace ExpandersDiscrepancyAndTucker.Walk

variable {V : Type} [Fintype V]

namespace Chain
variable (P : Chain V) [DecidableEq V]

def halfExp (s : Finset V) (t : ℝ) (i : V) := Real.exp (t * flag s i / 2)

omit [Fintype V] in
theorem half_sq (s : Finset V) (t : ℝ) (i : V) :
    halfExp s t i ^ 2 = Real.exp (t * flag s i) := by
  rw [halfExp, sq, ← Real.exp_add, add_halves]

theorem diagonal (s : Finset V) (t : ℝ) (x : V → ℝ) :
    size (halfExp s t * x) - t * size (flag s * (halfExp s t * x)) ≤ size x := by
  simp only [size, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ s
  · simp only [Pi.mul_apply, mul_pow, half_sq, flag, hi, ↓reduceIte, mul_one, one_mul]
    have h := Real.add_one_le_exp (-t)
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at h
    linarith [mul_le_mul_of_nonneg_right h (sq_nonneg (x i))]
  · simp [Pi.mul_apply, mul_pow, half_sq, flag, hi]

omit [DecidableEq V] in
theorem scalar_split {r : ℝ} (hu : r ≤ 1) (a b : ℝ) :
    r * a^2 ≤ r*(1+r/4) * b^2 + 5 * (a-b)^2 := by
  nlinarith [sq_nonneg (r*b-4*(a-b)), mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (a-b))]

variable [Nonempty V]

theorem local_energy (s : Finset V) {r : ℝ} (hr : 0 < r) (hu : r ≤ 1) (y : V → ℝ) :
    r * size (flag s*y) ≤ r*(avg (flag s) + r/4)*size y + 5 * size (center y) := by
  have a : r * size (flag s*y) ≤ r*(1+r/4)*avg y^2 * ∑ i, flag s i +
      5 * size (center y) := by
    simp only [size, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ s
    · simpa [flag,hi,center] using scalar_split hu (y i) (avg y)
    · simp [flag,hi, sq_nonneg]
  rw [← avg_total (flag s)] at a
  refine a.trans (add_le_add_left ?_ _)
  have b := (density_range s).1
  have c := (density_range s).2
  have d : avg y ^ 2 * Fintype.card V ≤ size y := by
    have e := size_nn (center y)
    rw [center_size] at e
    linarith
  calc
    _ = r*((1+r/4)*avg (flag s))*(avg y^2 * Fintype.card V) := by ring
    _ ≤ _ := by
      have hn := size_nn y
      gcongr
      nlinarith

omit [Nonempty V] [DecidableEq V] in
theorem mgf_scalar {l r μ Y X B C : ℝ} (hl : 0 ≤ l) (hu : l ≤ 1) (hr : 0 < r)
    (hv : r ≤ 1) (hm : 0 ≤ μ) (hs : μ ≤ 1) (hy : 0 ≤ Y) (hc : 0 ≤ C)
    (diag : Y - ((1-l)*r/32) * B ≤ X)
    (loc : r*B ≤ r*(μ+r/4)*Y + 5*C) :
    Y - (1-l)*C ≤ (1+((1-l)*r/32)*(μ+r/2))*X := by
  let t := (1-l)*r/32
  let L := 1+t*(μ+r/2)
  have dp : 0 ≤ 1-l := by linarith
  have tp : 0 ≤ t := by unfold t; positivity
  have tu : t ≤ r/32 := by unfold t; nlinarith
  have lp : 0 ≤ L := by unfold L; positivity
  have lu : L ≤ 1+r/16 := by unfold L; nlinarith
  have le1 : L*(μ+r/4) ≤ μ+r/2 := by
    nlinarith [mul_le_mul_of_nonneg_right lu (show 0 ≤ μ+r/4 by positivity)]
  have le2 : L*5 ≤ 32 := by linarith
  have z : L * (t*B) ≤ t*(μ+r/2)*Y + (1-l)*C := by
    have a := mul_le_mul_of_nonneg_left loc (show 0 ≤ L*(1-l)/32 by positivity)
    have b := mul_le_mul_of_nonneg_right le1 (show 0 ≤ t*Y by positivity)
    have c := mul_le_mul_of_nonneg_right le2 (show 0 ≤ (1-l)*C by positivity)
    unfold t at *
    linarith
  have a := mul_le_mul_of_nonneg_left diag lp
  change Y - (1-l)*C ≤ L*X
  change L * (Y - t*B) ≤ L*X at a
  linarith [show L*Y = Y + t*(μ+r/2)*Y by unfold L; ring]

theorem mgf_operator {l r : ℝ} (hl : 0 ≤ l) (hu : l ≤ 1) (c : Contracts P.step l)
    (hr : 0 < r) (hv : r ≤ 1) (s : Finset V) (k : ℕ) :
    let t := (1-l)*r/32
    let f := halfExp s t
    dot f ((P.tilt f)^[k] f) / Fintype.card V ≤
    Real.exp ((t*(avg (flag s)+r/2))*(k+1 : ℝ)) := by
  intro t f
  let u := t*(avg (flag s)+r/2)
  obtain ⟨hm,hs⟩ := density_range s
  have tp : 0 ≤ t := by unfold t; exact div_nonneg (mul_nonneg (sub_nonneg.mpr hu) hr.le) (by norm_num)
  have tu : t ≤ r/32 := by unfold t; nlinarith
  have up : 0 ≤ u := by unfold u; positivity
  have hL : 0 < 1+u := by positivity
  have e : Real.exp t ≤ 1+t*(1+r/2) := by
    have a := Real.add_one_le_exp (-t)
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at a
    apply le_of_mul_le_mul_left _ (show 0 < 1-t by linarith)
    have b : t*(1+r/2) ≤ r/2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left b tp]
  have start : size f ≤ Fintype.card V * (1+u) := by
    have b : size f ≤ ∑ i, (1 + t*(1+r/2)*flag s i) := by
      refine sum_le_sum fun i _ => ?_
      dsimp [f]
      rw [half_sq]
      by_cases hi : i ∈ s
      · simpa [flag,hi] using e
      · simp [flag,hi]
    rw [sum_add_distrib, ← mul_sum, ← avg_total (flag s), sum_const, card_univ, nsmul_eq_mul] at b
    unfold u
    linarith [mul_nonneg (show 0 ≤ t*r*Fintype.card V by positivity) (sub_nonneg.mpr hs)]
  have bd (x : V → ℝ) : |dot (f*x) (P.step (f*x))| ≤ (1+u) * size x :=
    (P.rayleigh hl c _).trans (mgf_scalar hl hu hr hv hm hs (size_nn _) (size_nn _)
      (diagonal s t x) (local_energy s hr hv _))
  calc
    _ ≤ (1+u)^(k+1) := by
      rw [div_le_iff₀ count_pos, pow_succ]
      refine (P.repeated f hL bd k).trans ?_
      linarith [mul_le_mul_of_nonneg_right start (pow_nonneg hL.le k)]
    _ ≤ (Real.exp u)^(k+1) := pow_le_pow_left₀ hL.le (by linarith [Real.add_one_le_exp u]) _
    _ = _ := by rw [← Real.exp_nat_mul, Nat.cast_add, Nat.cast_one,mul_comm]

end Chain
end ExpandersDiscrepancyAndTucker.Walk
