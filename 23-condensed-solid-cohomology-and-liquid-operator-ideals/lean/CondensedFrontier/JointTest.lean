import CondensedFrontier.JointEstimate

/-! A strict, normalised counterexample direction obtained by summing over
the columns of an oblique projection. The omitted inputs must vanish on
every trial. Overlap among the remaining blocks is allowed. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace CondensedFrontier.Joint
open Finset

variable {I J G : Type*} [Fintype I] [Fintype J]

lemma normalize {p : ℝ} (hp : 0 < p) (x y : J → I → ℝ) (v : I → ℝ)
    (hv : ∑ j, (edge (x j) (y j) v)^p < (energy v)^p) :
    ∃ w : I → ℝ, energy w = 1 ∧ ∑ j, (edge (x j) (y j) w)^p < 1 := by
  have he : 0 < energy v := by
    have hn : 0 ≤ energy v := sum_nonneg fun _ _ => sq_nonneg _
    refine hn.lt_of_ne (fun h => ?_)
    rw [← h,Real.zero_rpow hp.ne'] at hv
    exact hv.not_ge (sum_nonneg fun _ _ =>
      Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
  let a := (Real.sqrt (energy v))⁻¹
  have ha : 0 < a := inv_pos.mpr (Real.sqrt_pos_of_pos he)
  have hsq : a^2 * energy v = 1 := by
    rw [show a = _ from rfl,inv_pow,Real.sq_sqrt he.le,inv_mul_cancel₀ he.ne']
  refine ⟨a • v,?_,?_⟩
  · simp only [energy,Pi.smul_apply,smul_eq_mul,mul_pow,← mul_sum]
    exact hsq
  · have hsc (j) : edge (x j) (y j) (a • v) ^ p =
        (a^2)^p * edge (x j) (y j) v ^ p := by
      unfold edge
      rw [← Real.mul_rpow (sq_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
      congr 1
      rw [dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,abs_mul,abs_mul,
        abs_of_pos ha]
      ring
    simp only [hsc,← mul_sum]
    refine (mul_lt_mul_of_pos_left hv (Real.rpow_pos_of_pos (sq_pos_of_pos ha) p)).trans_eq ?_
    rw [← Real.mul_rpow (sq_nonneg _) he.le,hsq,Real.one_rpow]

variable [Fintype G] [DecidableEq I]

lemma cover {p : ℝ} (hp : 0 < p) (x y : J → I → ℝ) (d : I → I → ℝ)
    (s : G → Finset J) (hx : ∀ j, (∀ i, x j ⬝ᵥ d i = x j i) ∨ ∃ g, j ∈ s g) :
    (∑ i, ∑ j, edge (x j) (y j) (trial d i)^p) ≤
      ∑ g, ∑ j ∈ s g, ∑ i, edge (x j) (y j) (trial d i)^p := by
  classical
  let f (j) := ∑ i, edge (x j) (y j) (trial d i)^p
  have hf (j) : 0 ≤ f j := sum_nonneg fun _ _ =>
    Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _
  let w (j g) := if j ∈ s g then f j else 0
  have hw (j g) : 0 ≤ w j g := by unfold w; split; exact hf _; exact le_rfl
  have he (j) : f j ≤ ∑ g, w j g := by
    rcases hx j with h|⟨g,h⟩
    · have ha : f j = 0 := sum_eq_zero fun i _ => by
        unfold edge
        rw [eval_trial,h i,sub_self,abs_zero,zero_mul,Real.zero_rpow hp.ne']
      rw [ha]
      exact sum_nonneg fun _ _ => hw _ _
    · have hb := single_le_sum (f := w j) (fun a _ => hw j a) (mem_univ g)
      simpa only [w,h,↓reduceIte] using hb
  rw [sum_comm]
  refine (sum_le_sum (s := univ) (fun j _ => he j)).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun g _ => ?_
  simp only [w,← sum_filter]
  rw [show univ.filter (fun j => j ∈ s g) = s g by ext; simp]

theorem obstruction {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (x y : J → I → ℝ) (d : I → I → ℝ) (s : G → Finset J)
    (hx : ∀ j, (∀ i, x j ⬝ᵥ d i = x j i) ∨ ∃ g, j ∈ s g)
    (hgap : (∑ i, energy (d i)) +
      ∑ g, bill p ((s g).card * Fintype.card I)
        (direct x y d (s g) + moved x y d (s g)) < (Fintype.card I:ℝ)/4) :
    ∃ w : I → ℝ, energy w = 1 ∧ ∑ j, edge (x j) (y j) w ^ p < 1 := by
  by_contra h
  have hb (i : I) : 1/4 ≤ energy (d i) + ∑ j, edge (x j) (y j) (trial d i)^p :=
    (trial_mass hp hp' d i).trans (add_le_add_right
      (le_of_not_gt (fun ht => h (normalize hp x y _ ht))) _)
  have he := sum_le_sum (s := univ) (fun i _ => hb i)
  rw [sum_const,card_univ,nsmul_eq_mul,sum_add_distrib] at he
  have ha := (cover hp x y d s hx).trans
    (sum_le_sum fun g _ => aggregate hp hp' (s g) x y d)
  exact hgap.not_ge (by linarith only [he,ha])

end CondensedFrontier.Joint
