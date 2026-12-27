module
public import ExpandersDiscrepancyAndTucker.WalkDirichlet

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
open Finset
namespace ExpandersDiscrepancyAndTucker.Walk

variable {V : Type} [Fintype V]

def SymOp (A : (V → ℝ) → V → ℝ) := ∀ x y, dot x (A y) = dot y (A x)

theorem left_add (x y z : V → ℝ) : dot (x+y) z = dot x z + dot y z := by
  simp [dot,add_mul,sum_add_distrib]

theorem left_sub (x y z : V → ℝ) : dot (x-y) z = dot x z - dot y z := by
  simp [dot,sub_mul,sum_sub_distrib]

theorem polar {A : (V → ℝ) → V → ℝ} (ha : SymOp A) {l : ℝ} (x y : V → ℝ)
    (hp : |dot (x+y) (A (x+y))| ≤ l * size (x+y))
    (hm : |dot (x-y) (A (x-y))| ≤ l * size (x-y)) :
    2 * dot x (A y) ≤ l * (size x + size y) := by
  have e : size (x+y) + size (x-y) = 2 * (size x + size y) := by
    simp only [size, Pi.add_apply,Pi.sub_apply,← sum_add_distrib,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [left_add, ha x, ha y, left_add, left_add, ha y x] at hp
  rw [left_sub, ha x, ha y, left_sub, left_sub, ha y x] at hm
  linarith [(abs_le.mp hp).2, (abs_le.mp hm).1, congrArg (l * ·) e]

theorem norm_from_pair {A : (V → ℝ) → V → ℝ} (ha : SymOp A) {l : ℝ} (hl : 0 < l)
    (y : V → ℝ) (h : 2 * dot (fun i => l * y i) (A (A y)) ≤
      l * (size (fun i => l * y i) + size (A y))) : size (A y) ≤ l^2 * size y := by
  have e : dot (fun i => l * y i) (A (A y)) = l * size (A y) := by
    rw [← self, show dot (A y) (A y) = _ from ha (A y) y]
    simp [dot, mul_sum, mul_assoc]
  have s : size (fun i => l * y i) = l^2 * size y := by simp [size, mul_pow, mul_sum]
  rw [e,s] at h
  apply le_of_mul_le_mul_left _ hl
  linarith

theorem total_sz [Nonempty V] (x : V → ℝ) :
    (∑ i, x i)^2 / Fintype.card V = avg x ^ 2 * Fintype.card V := by
  rw [← avg_total, mul_pow, mul_div_assoc, sq (Fintype.card V : ℝ),
    mul_div_cancel_right₀ _ count_pos.ne']

namespace Chain
variable (P : Chain V)

theorem rayleigh [Nonempty V] {l : ℝ} (hl : 0 ≤ l) (c : Contracts P.step l) (x : V → ℝ) :
    |dot x (P.step x)| ≤ size x - (1-l) * size (center x) := by
  have a := contract_dot hl c (center x) _ (total_center x)
  have b : avg (P.step x) = avg x := by simp [avg,balance]
  rw [mul_assoc,Real.mul_self_sqrt (size_nn _),comm_center,centered_dot,b,
    ← avg_total,center_size] at a
  rw [abs_le,center_size]
  constructor <;> linarith [(abs_le.mp a).1,(abs_le.mp a).2,
    show 0 ≤ avg x ^ 2 * Fintype.card V by positivity]

def tilt (f x : V → ℝ) := f * P.step (f * x)

theorem tilt_dot (f x y : V → ℝ) : dot x (P.tilt f y) = dot (f*x) (P.step (f*y)) := by
  simp only [dot, tilt, Pi.mul_apply]
  exact sum_congr rfl fun i _ => by ring

theorem tilt_sym (f : V → ℝ) : SymOp (P.tilt f) := by
  intro x y
  rw [tilt_dot,tilt_dot,adj]

theorem repeated (f : V → ℝ) {L : ℝ} (hL : 0 < L)
    (h : ∀ x, |dot (f*x) (P.step (f*x))| ≤ L * size x) (k : ℕ) :
    dot f ((P.tilt f)^[k] f) ≤ size f * L^k := by
  have q (x : V → ℝ) : |dot x (P.tilt f x)| ≤ L * size x := by
    rw [tilt_dot]; exact h _
  have c (y : V → ℝ) : size (P.tilt f y) ≤ L^2 * size y :=
    norm_from_pair (P.tilt_sym f) hL y (polar (P.tilt_sym f) _ _ (q _) (q _))
  have e : size ((P.tilt f)^[k] f) ≤ (L^k)^2 * size f := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ L k, mul_pow]
      exact (c _).trans (by linarith [mul_le_mul_of_nonneg_left ih (sq_nonneg L)])
  refine (le_abs_self _).trans ((schwarz _ _).trans ?_)
  calc
    _ ≤ Real.sqrt (size f) * Real.sqrt ((L^k)^2 * size f) := by gcongr
    _ = _ := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), mul_left_comm,
        Real.mul_self_sqrt (size_nn _), mul_comm]

variable [DecidableEq V] [Nonempty V]

theorem density_range (s : Finset V) : 0 ≤ avg (flag s) ∧ avg (flag s) ≤ 1 := by
  rw [avg, sum_flag, div_le_iff₀ count_pos, one_mul]
  exact ⟨by positivity, by exact_mod_cast s.card_le_univ⟩

theorem restricted {l : ℝ} (hl : 0 ≤ l) (hu : l ≤ 1) (c : Contracts P.step l)
    (s : Finset V) (x : V → ℝ) :
    |dot (flag s*x) (P.step (flag s*x))| ≤
      (avg (flag s) + l*(1-avg (flag s))) * size x := by
  let y := flag s * x
  have e : size y ≤ size x := by
    refine sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ s <;> simp [y,flag,hi,sq_nonneg]
  have t : avg y ^ 2 * Fintype.card V ≤ avg (flag s) * size x := by
    rw [← total_sz, avg, sum_flag, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by
      rw [← flag_size s]
      exact sum_mul_sq_le_sq_mul_sq univ (flag s) x) count_pos.le
  refine (P.rayleigh hl c y).trans ?_
  rw [center_size]
  linarith [mul_le_mul_of_nonneg_left e hl,
    mul_le_mul_of_nonneg_left t (sub_nonneg.mpr hu)]

theorem hitting_operator {l : ℝ} (hl : 0 ≤ l) (hu : l ≤ 1) (c : Contracts P.step l)
    (s : Finset V) (k : ℕ) :
    dot (flag s) ((P.tilt (flag s))^[k] (flag s)) / Fintype.card V ≤
    avg (flag s) * (avg (flag s) + l*(1-avg (flag s)))^k := by
  rcases s.eq_empty_or_nonempty with he|hs
  · simp [he,flag,dot,avg]
  have hp : 0 < avg (flag s) := by
    rw [avg,sum_flag]
    have := card_pos.mpr hs
    positivity
  have h := P.repeated (flag s) (add_pos_of_pos_of_nonneg hp
    (mul_nonneg hl (sub_nonneg.mpr (density_range s).2))) (P.restricted hl hu c s) k
  rw [flag_size] at h
  conv_rhs => lhs; rw [avg, sum_flag]
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right h count_pos.le

end Chain
end ExpandersDiscrepancyAndTucker.Walk
