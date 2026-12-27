module
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
open Finset
namespace ExpandersDiscrepancyAndTucker.Walk

variable {V : Type} [Fintype V]

def dot (x y : V → ℝ) : ℝ := ∑ i, x i * y i

def size (x : V → ℝ) : ℝ := ∑ i, x i ^ 2

def avg (x : V → ℝ) : ℝ := (∑ i, x i) / Fintype.card V

def center (x : V → ℝ) (i : V) := x i - avg x

theorem size_nn (x : V → ℝ) : 0 ≤ size x := sum_nonneg fun _ _ => sq_nonneg _

theorem count_pos [Nonempty V] : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos

theorem avg_total [Nonempty V] (x : V → ℝ) : avg x * Fintype.card V = ∑ i, x i :=
  div_mul_cancel₀ _ count_pos.ne'

theorem total_center [Nonempty V] (x : V → ℝ) : ∑ i, center x i = 0 := by
  simp [center, sum_sub_distrib, mul_comm (Fintype.card V : ℝ), avg_total]

theorem center_size [Nonempty V] (x : V → ℝ) :
    size (center x) = size x - avg x ^ 2 * Fintype.card V := by
  simp only [size, center, sub_sq, sum_add_distrib, sum_sub_distrib,
    sum_const, card_univ, nsmul_eq_mul, ← sum_mul, ← mul_sum]
  rw [← avg_total x]
  ring

theorem smaller [Nonempty V] (x : V → ℝ) : size (center x) ≤ size x := by
  rw [center_size]
  exact sub_le_self _ (by positivity)

theorem schwarz (x y : V → ℝ) :
    |dot x y| ≤ Real.sqrt (size x) * Real.sqrt (size y) := by
  rw [← Real.sqrt_mul (size_nn x), Real.le_sqrt (abs_nonneg _) (mul_nonneg (size_nn x) (size_nn y)),
    sq_abs]
  exact sum_mul_sq_le_sq_mul_sq univ x y

theorem self (x : V → ℝ) : dot x x = size x := by simp [dot, size, sq]

theorem centered_dot [Nonempty V] (x y : V → ℝ) :
    dot (center x) (center y) = dot x y - avg y * ∑ i, x i := by
  simp only [dot, center, sub_mul, mul_sub, sum_sub_distrib, ← sum_mul,
    ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  rw [← avg_total x, ← avg_total y]
  ring

def Contracts (P : (V → ℝ) → V → ℝ) (l : ℝ) : Prop :=
  ∀ x, (∑ i, x i) = 0 → size (P x) ≤ l ^ 2 * size x

theorem contract_dot {P : (V → ℝ) → V → ℝ} {l : ℝ} (hl : 0 ≤ l)
    (h : Contracts P l) (x y : V → ℝ) (hy : ∑ i, y i = 0) :
    |dot x (P y)| ≤ l * Real.sqrt (size x) * Real.sqrt (size y) := by
  refine (schwarz _ _).trans ?_
  rw [mul_assoc, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq hl, ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt (h y hy)

structure Chain (V : Type) [Fintype V] where
  w : V → V → ℝ
  nn : ∀ i j, 0 ≤ w i j
  sym : ∀ i j, w i j = w j i
  row : ∀ i, ∑ j, w i j = 1

namespace Chain

variable (P : Chain V)
def step (x : V → ℝ) (i : V) : ℝ := ∑ j, P.w i j * x j

theorem col (j : V) : ∑ i, P.w i j = 1 := by
  simp_rw [fun i => P.sym i j]
  exact P.row _

theorem balance (x : V → ℝ) : ∑ i, P.step x i = ∑ i, x i := by
  unfold step
  rw [sum_comm]
  simp [← sum_mul, col]

theorem adj (x y : V → ℝ) : dot x (P.step y) = dot y (P.step x) := by
  simp only [dot, step, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [P.sym j i]
  ring

theorem comm_center (x : V → ℝ) : P.step (center x) = center (P.step x) := by
  ext i
  simp [step, center, mul_sub, sum_sub_distrib, ← sum_mul, row, show avg (P.step x) = avg x by
    simp [avg, balance]]

def dirichlet (x : V → ℝ) : ℝ := ∑ i, ∑ j, P.w i j * (x i - x j) ^ 2

theorem marginal (x : V → ℝ) :
    ∑ i, ∑ j, P.w i j * (x i + x j) = 2 * ∑ i, x i := by
  simp only [mul_add, sum_add_distrib]
  rw [sum_comm (f := fun i j => P.w i j * x j)]
  simp [← sum_mul, row, col, two_mul]

theorem energy (x : V → ℝ) :
    P.dirichlet x = 2 * (size x - dot x (P.step x)) := by
  rw [mul_sub, show 2 * size x = _ from (P.marginal (fun i => x i ^ 2)).symm]
  simp only [dirichlet, dot, step, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem energy_center (x : V → ℝ) : P.dirichlet (center x) = P.dirichlet x := by
  simp [dirichlet, center]

def GapBound (g : ℝ) : Prop :=
  ∀ x, ∑ i, x i = 0 → 2 * g * size x ≤ P.dirichlet x

def gap : ℝ := sSup {g | P.GapBound g}

theorem zero_gap : P.GapBound 0 := by
  intro x _
  simp only [mul_zero, zero_mul]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (P.nn i j) (sq_nonneg _)

variable [DecidableEq V]

def flag (s : Finset V) (i : V) : ℝ := if i ∈ s then 1 else 0

theorem sum_flag (s : Finset V) : ∑ i, flag s i = (s.card : ℝ) := by simp [flag]
theorem flag_size (s : Finset V) : size (flag s) = (s.card : ℝ) := by
  simp [size, flag, ite_pow]

theorem flag_var [Nonempty V] (s : Finset V) :
    size (center (flag s)) = s.card * (1 - avg (flag s)) := by
  rw [center_size, flag_size, sq, mul_assoc, avg_total, sum_flag]
  ring

def flow (s t : Finset V) : ℝ := dot (flag s) (P.step (flag t))

theorem flow_sum (s t : Finset V) : P.flow s t = ∑ i ∈ s, ∑ j ∈ t, P.w i j := by
  simp [flow, dot, flag, step, mul_ite, ite_mul]

theorem flag_energy (s : Finset V) :
    P.dirichlet (flag s) = 2 * P.flow s sᶜ := by
  rw [energy, flag_size]
  have e : P.flow s s + P.flow s sᶜ = s.card := by
    simp only [flow_sum, ← sum_add_distrib, sum_add_sum_compl, row, sum_const, nsmul_eq_mul, mul_one]
  unfold flow at *
  rw [← e, add_sub_cancel_left]

theorem mixing_variance [Nonempty V] {l : ℝ} (hl : 0 ≤ l) (h : Contracts P.step l) (s t : Finset V) :
    |P.flow s t - s.card * (t.card : ℝ) / Fintype.card V| ≤
    l * Real.sqrt (size (center (flag s))) * Real.sqrt (size (center (flag t))) := by
  have a := contract_dot hl h (center (flag s)) _ (total_center (flag t))
  rw [comm_center, centered_dot, avg, balance, sum_flag, sum_flag, div_mul_eq_mul_div,
    mul_comm (t.card : ℝ)] at a
  exact a

theorem expander_mixing [Nonempty V] {l : ℝ} (hl : 0 ≤ l) (h : Contracts P.step l) (s t : Finset V) :
    |P.flow s t - s.card * (t.card : ℝ) / Fintype.card V| ≤
    l * Real.sqrt ((s.card : ℝ) * t.card) := by
  refine (P.mixing_variance hl h s t).trans ?_
  rw [Real.sqrt_mul (by positivity), ← mul_assoc]
  have b (u : Finset V) := (smaller (flag u)).trans_eq (flag_size u)
  gcongr <;> apply b

theorem alon_chung [Nonempty V] {l : ℝ} (hl : 0 ≤ l) (h : Contracts P.step l) (s : Finset V) :
    P.flow s s / 2 ≤ ((s.card : ℝ)^2 / Fintype.card V +
      l * s.card * (1 - s.card / (Fintype.card V : ℝ))) / 2 := by
  have a := (le_abs_self _).trans (P.mixing_variance hl h s s)
  rw [mul_assoc, Real.mul_self_sqrt (size_nn _), flag_var, avg, sum_flag] at a
  rw [sq]
  linarith

end Chain
end ExpandersDiscrepancyAndTucker.Walk
