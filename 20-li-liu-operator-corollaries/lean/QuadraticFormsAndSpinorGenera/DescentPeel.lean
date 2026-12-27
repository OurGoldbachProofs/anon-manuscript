import QuadraticFormsAndSpinorGenera.Descent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Peeling off one parameter, with prescribed linear orthogonality conditions. -/

namespace QuadraticFormsAndSpinorGenera
namespace Cassels

open Polynomial
open scoped nonZeroDivisors

variable {ι : Type*} [Fintype ι] {F : Type*} [Field F] {a : ι → F} {U : Set (ι → F)}

theorem orth_coeff {y : ι → F[X]} (ho : Orth (C ∘ a) (extSet C U) y) (k : ℕ) :
    Orth a U (fun i => (y i).coeff k) := by
  intro u hu
  have h := congrArg (fun p : F[X] => p.coeff k) (ho _ ⟨u,hu,rfl⟩)
  simp only [pair, Function.comp_apply, finsetSum_coeff, ← map_mul,
    coeff_C_mul, coeff_zero] at h
  exact h

theorem middle_coeff (a : ι → F) (y : ι → F[X]) :
    (diag (C ∘ a) y).coeff 1 =
      2 * pair a (fun i => (y i).coeff 0) (fun i => (y i).coeff 1) := by
  unfold diag pair
  rw [finsetSum_coeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Function.comp_apply, coeff_C_mul, sq, coeff_mul,
    show Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0,1), (1,0)} by decide]
  simp only [Finset.sum_insert (by decide : (0,1) ∉ ({(1,0)} : Finset (ℕ × ℕ))),
    Finset.sum_singleton]
  ring

theorem peel [NeZero (2 : F)] (ha : Anis a) (c d : F) (x : ι → RatFunc F)
    (hx : diag (algebraMap F (RatFunc F) ∘ a) x =
      algebraMap F (RatFunc F) d + algebraMap F (RatFunc F) c * RatFunc.X ^ 2)
    (ho : Orth (algebraMap F (RatFunc F) ∘ a) (extSet (algebraMap F (RatFunc F)) U) x) :
    ∃ v w : ι → F, diag a v = d ∧ diag a w = c ∧ pair a v w = 0 ∧
      Orth a U v ∧ Orth a U w := by
  obtain ⟨y,hy,hoy⟩ := orth_representation ha (C d + C c * X^2) x
    (by rw [hx, map_add, map_mul, map_pow, RatFunc.algebraMap_X]; rfl) ho
  have hb := degree_bound ha y (k := 1) (by
    rw [hy]
    apply (natDegree_add_le _ _).trans
    exact max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  refine ⟨_, _, ?_, ?_, ?_, orth_coeff hoy 0, orth_coeff hoy 1⟩
  · have h := congrArg (eval (0 : F)) hy
    simpa [diag, eval_finsetSum, coeff_zero_eq_eval_zero] using h
  · rw [← top_coeff y 1 hb, hy]
    simp
  · apply (mul_eq_zero.mp (show 2 * pair a (fun i => (y i).coeff 0)
        (fun i => (y i).coeff 1) = 0 by
      rw [← middle_coeff,hy]
      simp)).resolve_left (NeZero.ne _)

theorem specialize [NeZero (2 : F)] (ha : Anis a) (d : F) (x : ι → RatFunc F)
    (hx : diag (algebraMap F (RatFunc F) ∘ a) x = algebraMap F (RatFunc F) d)
    (ho : Orth (algebraMap F (RatFunc F) ∘ a) (extSet (algebraMap F (RatFunc F)) U) x) :
    ∃ v, diag a v = d ∧ Orth a U v := by
  obtain ⟨v,_,hv,_,_,ho',_⟩ := peel ha 0 d x (by rw [hx,map_zero,zero_mul,add_zero]) ho
  exact ⟨v,hv,ho'⟩

/-- Move a vector to the orthogonal complement of any other vector of the
same norm as its old normal, using reflection in the difference. -/
theorem retarget (ha : Anis a) {v w t : ι → F}
    (hv : Orth a U v) (hw : Orth a U w) (ht : Orth a U t)
    (hp : pair a v w = 0) (htw : diag a t = diag a w) :
    ∃ z, diag a z = diag a v ∧ Orth a (insert t U) z := by
  by_cases he : t = w
  · refine ⟨v,rfl,?_⟩
    intro u hu
    rcases hu with h|h
    · rw [show u = t from h, he, pair_comm, hp]
    exact hv u h
  let r := fun i => 1 * t i + (-1) * w i
  have hr : diag a r ≠ 0 := by
    intro hz
    apply he
    funext i
    have h : 1 * t i + (-1) * w i = 0 := congrFun (ha _ hz) i
    linear_combination h
  have ht' : 2 * pair a t r = diag a r := by
    dsimp only [r]
    rw [pair_linear, expand, pair_self, htw]
    ring
  have hv' : pair a v r = pair a v t := by
    dsimp only [r]
    rw [pair_linear, hp]
    ring
  let c := -(2 * pair a v t) / diag a r
  refine ⟨fun i => 1 * v i + c * r i, ?_, ?_⟩
  · rw [expand,hv']
    dsimp only [c]
    field_simp
    ring
  intro u hu
  rcases hu with h|h
  · rw [show u = t from h, pair_linear, pair_comm a t v]
    dsimp only [c]
    field_simp
    linear_combination -pair a v t * ht'
  exact orth_linear hv (orth_linear ht hw _ _) _ _ u h

end Cassels
end QuadraticFormsAndSpinorGenera
