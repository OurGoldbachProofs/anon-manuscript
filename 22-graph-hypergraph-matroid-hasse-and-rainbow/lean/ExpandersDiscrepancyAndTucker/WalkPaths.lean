module
public import ExpandersDiscrepancyAndTucker.WalkMoment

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
variable (P : Chain V)

/-- Conditional expectation for a path with k steps and prescribed first vertex. -/
noncomputable def expect : (k : ℕ) → ((Fin (k+1) → V) → ℝ) → V → ℝ
  | 0, F, i => F (fun _ => i)
  | k+1, F, i => ∑ j, P.w i j * expect k (fun x => F (Fin.cons i x)) j

theorem monotone_path (k : ℕ) (F G : (Fin (k+1) → V) → ℝ) (h : ∀ x, F x ≤ G x) (i : V) :
    P.expect k F i ≤ P.expect k G i := by
  induction k generalizing i with
  | zero => exact h _
  | succ k ih =>
    rw [expect, expect]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih _ _ (fun x => h _) j) (P.nn i j)

theorem path_const (k : ℕ) (r : ℝ) (i : V) : P.expect k (fun _ => r) i = r := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp [expect, ih, ← sum_mul, row]

theorem path_scale (k : ℕ) (F : (Fin (k+1) → V) → ℝ) (r : ℝ) (i : V) :
    P.expect k (fun x => r * F x) i = r * P.expect k F i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [expect, expect, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [ih]
    ring

open scoped Classical in
def prob (k : ℕ) (E : (Fin (k+1) → V) → Prop) :=
  avg (P.expect k (fun x => if E x then 1 else 0))

theorem law [Nonempty V] (k : ℕ) : P.prob k (fun _ => True) = 1 ∧
    ∀ E, 0 ≤ P.prob k E ∧ P.prob k E ≤ 1 := by
  classical
  have one : avg (P.expect k (fun _ => 1)) = 1 := by
    simp [avg, path_const, count_pos.ne']
  constructor
  · simpa [prob] using one
  intro E
  rw [prob]
  constructor
  · have z : avg (P.expect k (fun _ => 0)) = 0 := by simp [avg,path_const]
    conv_lhs => rw [← z]
    exact div_le_div_of_nonneg_right (sum_le_sum fun i _ =>
      P.monotone_path k _ _ (fun x => by split <;> norm_num) i) count_pos.le
  · conv_rhs => rw [← one]
    exact div_le_div_of_nonneg_right (sum_le_sum fun i _ =>
      P.monotone_path k _ _ (fun x => by split <;> norm_num) i) count_pos.le

theorem path_product (f : V → ℝ) (k : ℕ) (i : V) :
    P.expect k (fun x => ∏ j, f (x j) ^ 2) i = f i * ((P.tilt f)^[k] f) i := by
  induction k generalizing i with
  | zero => simp [expect, sq]
  | succ k ih =>
    rw [expect, Function.iterate_succ_apply']
    simp only [Fin.prod_univ_succ (n := k+1), Fin.cons_zero, Fin.cons_succ, path_scale, ih,
      tilt, Pi.mul_apply, step, mul_sum]
    exact sum_congr rfl fun j _ => by ring

variable [Nonempty V] [DecidableEq V]

theorem hitting {l : ℝ} (hl : 0 ≤ l) (hu : l ≤ 1) (c : Contracts P.step l)
    (s : Finset V) (k : ℕ) :
    P.prob k (fun x => ∀ j, x j ∈ s) ≤
    avg (flag s) * (avg (flag s) + l*(1-avg (flag s)))^k := by
  classical
  have e : (fun x : Fin (k+1) → V => @ite ℝ (∀ j, x j ∈ s) (Classical.propDecidable _) 1 0) =
      (fun x => ∏ j, flag s (x j) ^ 2) := by
    ext x
    split
    next h => simp [flag,h]
    next h =>
      push Not at h
      obtain ⟨j,hj⟩ := h
      exact (prod_eq_zero (mem_univ j) (by simp [flag,hj])).symm
  change avg (P.expect k (fun x => @ite ℝ (∀ j, x j ∈ s) (Classical.propDecidable _) 1 0)) ≤ _
  rw [e]
  simp only [avg, path_product]
  exact P.hitting_operator hl hu c s k

theorem chernoff {l r : ℝ} (hl : 0 ≤ l) (hu : l ≤ 1) (c : Contracts P.step l)
    (hr : 0 < r) (hv : r ≤ 1) (s : Finset V) (k : ℕ) :
    P.prob k (fun x => (avg (flag s)+r)*(k+1 : ℝ) ≤ ∑ j, flag s (x j)) ≤
      Real.exp (-(1-l)*r^2*(k+1 : ℝ)/64) := by
  classical
  let t := (1-l)*r/32
  let a := (avg (flag s)+r)*(k+1 : ℝ)
  let F := fun x : Fin (k+1) → V => ∏ j, halfExp s t (x j) ^ 2
  let E := fun x : Fin (k+1) → V => a ≤ ∑ j, flag s (x j)
  have tp : 0 ≤ t := div_nonneg (mul_nonneg (sub_nonneg.mpr hu) hr.le) (by norm_num)
  have b (x : Fin (k+1) → V) :
      (if E x then (1:ℝ) else 0) ≤ Real.exp (-(t*a)) * F x := by
    simp only [F, half_sq, ← Real.exp_sum, ← mul_sum, ← Real.exp_add]
    split
    next h =>
      rw [Real.one_le_exp_iff]
      linarith [show t*a ≤ t*∑ j,flag s (x j) from
        mul_le_mul_of_nonneg_left h tp]
    next => exact (Real.exp_pos _).le
  have m : P.prob k E ≤ Real.exp (-(t*a)) * avg (P.expect k F) := by
    rw [prob, avg, avg, ← mul_div_assoc, mul_sum]
    apply div_le_div_of_nonneg_right _ count_pos.le
    refine sum_le_sum fun i _ => ?_
    rw [← path_scale]
    exact P.monotone_path k _ _ b i
  have z : avg (P.expect k F) ≤ Real.exp ((t*(avg (flag s)+r/2))*(k+1 : ℝ)) := by
    simp only [avg, F, path_product]
    exact P.mgf_operator hl hu c hr hv s k
  refine m.trans ((mul_le_mul_of_nonneg_left z (Real.exp_pos _).le).trans_eq ?_)
  rw [← Real.exp_add]
  congr 1
  unfold t a
  ring

end Chain
end ExpandersDiscrepancyAndTucker.Walk
