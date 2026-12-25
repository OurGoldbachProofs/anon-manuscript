import AffineShiftedStrip.LocalAdmissibility

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AffineShiftedStrip
open Finset

namespace Singular
open AffineShiftedStrip.Affine
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]

def solutions (p s t : K) : ℝ :=
  ∑ x : K, ∑ y : K, if p*y = s*x+t then starUnit x * starUnit y else 0

theorem solution_swap (p s t : K) : solutions p s t = solutions s p (-t) := by
  unfold solutions
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  have he : p*y = s*x+t ↔ s*x = p*y + -t := by
    rw [← sub_eq_add_neg,eq_sub_iff_add_eq,eq_comm]
  simp only [he,mul_comm (starUnit x)]

theorem reduce_solution {p : K} (hp : p ≠ 0) (s t : K) :
    solutions p s t = ∑ x : K, starUnit x * starUnit (s*x+t) := by
  apply sum_congr rfl
  intro x _
  have he (y : K) : p*y = s*x+t ↔ y = (s*x+t)/p := by
    rw [eq_div_iff hp,mul_comm]
  simp [he,starUnit,isUnit_iff_ne_zero,hp]

theorem field_units : (∑ x : K, starUnit x) = (Fintype.card K : ℝ)-1 := by
  have he (x : K) : starUnit x = 1 - (if x = 0 then (1:ℝ) else 0) := by
    by_cases hx : x = 0 <;> simp [starUnit,isUnit_iff_ne_zero,hx]
  simp [he,sum_sub_distrib]

theorem degenerate {p : K} (hp : p ≠ 0) (t : K) :
    solutions p 0 t = allowed (Fintype.card K) True (t=0) := by
  simp only [reduce_solution hp,zero_mul,zero_add,← sum_mul,field_units]
  by_cases ht : t = 0 <;> simp [starUnit,isUnit_iff_ne_zero,allowed,ht]

theorem regular {p s : K} (hp : p ≠ 0) (hs : s ≠ 0) (t : K) :
    solutions p s t = allowed (Fintype.card K) False (t=0) := by
  have he (x : K) : starUnit (s*x+t) =
      1 - (if x = -t/s then (1:ℝ) else 0) := by
    have he' : s*x+t = 0 ↔ x = -t/s := by
      rw [add_eq_zero_iff_eq_neg,eq_div_iff hs,mul_comm]
    by_cases hx : x = -t/s
    · rw [he'.mpr hx,ite_eq_left hx]
      simp [starUnit]
    · simp [starUnit,isUnit_iff_ne_zero,ne_eq,he',hx]
  rw [reduce_solution hp]
  simp only [he,mul_sub,mul_one,sum_sub_distrib,field_units,mul_ite,mul_zero,sum_ite_eq',
    mem_univ,ite_true]
  by_cases ht : t = 0
  · simp [starUnit,isUnit_iff_ne_zero,allowed,ht]
  · have hnt := div_ne_zero (neg_ne_zero.mpr ht) hs
    simp [starUnit,isUnit_iff_ne_zero,allowed,ht,hnt]
    ring

theorem field_factor (p s t : K) (h : p ≠ 0 ∨ s ≠ 0) :
    solutions p s t / (Fintype.card K:ℝ) / (1-1/(Fintype.card K:ℝ))^2 =
      factor (Fintype.card K) (p*s=0) (t=0) := by
  rw [← normalize _ (by exact_mod_cast Fintype.one_lt_card (α := K))]
  by_cases hp : p = 0
  · subst p
    rw [solution_swap,degenerate (h.resolve_left (by simp))]
    simp [allowed]
  by_cases hs : s = 0
  · subst s
    rw [degenerate hp]
    simp [allowed]
  rw [regular hp hs]
  simp [allowed,hp,hs]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Field (A i)] [∀ i, Fintype (A i)]

theorem crt_solutions (p s t : ∀ i, A i) :
    (∑ x : ∀ i, A i, ∑ y : ∀ i, A i,
      if p*y = s*x+t then starUnit x * starUnit y else 0) =
      ∏ i, solutions (p i) (s i) (t i) := by
  unfold solutions
  rw [Fintype.prod_sum (κ := A)]
  apply sum_congr rfl
  intro x _
  rw [Fintype.prod_sum (κ := A)]
  apply sum_congr rfl
  intro y _
  by_cases h : p*y = s*x+t
  · rw [ite_eq_left h,star_product,star_product,← prod_mul_distrib]
    exact prod_congr rfl (fun i _ => (ite_eq_left (congrFun h i)).symm)
  · rw [ite_eq_right h]
    obtain ⟨i,hi⟩ : ∃ i, p i * y i ≠ s i * x i + t i := by
      by_contra! hn
      exact h (funext hn)
    exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm

end Singular
end AffineShiftedStrip
