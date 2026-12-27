module
public import InterlacingAndEntropy.EntropyMixedRank

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace InterlacingAndEntropy.Mixed
open Finset Matrix


variable {V Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω]

theorem step_mean (M : Matrix V V ℂ) (w : Ω → ℂ) (v : Ω → V → ℂ)
    (hw : ∑ i, w i = 1) :
    step (mean w v) Matrix.det M = expect w v Matrix.det M := by
  unfold expect
  simp_rw [← step_rank_one, step, (det_derivative M _).deriv]
  rw [mean, slope_sum]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hw, one_mul]

/-- Directional differentiation of a linear combination of translated determinants. -/
theorem step_shift {T : Type} [Fintype T] (M A : Matrix V V ℂ)
    (p : T → ℂ) (B : T → Matrix V V ℂ) :
    step A (fun X => ∑ k, p k * (X - B k).det) M =
      ∑ k, p k * step A Matrix.det (M - B k) := by
  have hd := HasDerivAt.fun_sum (u := univ)
    (fun i _ => (det_derivative (M - B i) A).const_mul (p i))
  have he (t : ℂ) (i : T) : M + t • A - B i = M - B i + t • A := by
    rw [sub_add_eq_add_sub]
  simp only [step, he, hd.deriv, (det_derivative _ _).deriv, mul_sub, sum_sub_distrib]

/-- An explicit independent product law. Complex coefficients need only sum to one. -/
theorem independent {n : ℕ} (w : Fin n → Ω → ℂ) (v : Fin n → Ω → V → ℂ)
    (hw : ∀ j, ∑ i, w j i = 1) (M : Matrix V V ℂ) :
    mixed (List.ofFn fun j => mean (w j) (v j)) M =
      ∑ f : Fin n → Ω, (∏ j, w j (f j)) *
        (M - ∑ j, vecMulVec (v j (f j)) (star (v j (f j)))).det := by
  induction n generalizing M with
  | zero => simp [mixed_nil]
  | succ n ih =>
    let p := fun f : Fin n → Ω => ∏ j, w j.succ (f j)
    let B := fun f : Fin n → Ω => ∑ j, vecMulVec (v j.succ (f j)) (star (v j.succ (f j)))
    have ht : mixed (List.ofFn fun j : Fin n => mean (w j.succ) (v j.succ)) =
        fun X => ∑ f, p f * (X - B f).det :=
      funext (ih (fun j => w j.succ) (fun j => v j.succ) (fun j => hw j.succ))
    rw [List.ofFn_succ, mixed_cons, ht, step_shift,
      ← (Fin.consEquiv (fun _ : Fin (n+1) => Ω)).sum_comp, Fintype.sum_prod_type]
    simp_rw [step_mean _ _ _ (hw 0), expect, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun f _ => ?_
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, p, B]
    rw [← sub_sub, sub_right_comm]
    ring

/-- Deterministic rank-one factors give the ordinary characteristic determinant. -/
theorem deterministic {n : ℕ} (v : Fin n → V → ℂ) (M : Matrix V V ℂ) :
    mixed (List.ofFn fun j => vecMulVec (v j) (star (v j))) M =
      (M - ∑ j, vecMulVec (v j) (star (v j))).det := by
  simpa [mean] using independent (fun _ _ => 1) (fun j (_ : Unit) => v j) (by simp) M

end InterlacingAndEntropy.Mixed
