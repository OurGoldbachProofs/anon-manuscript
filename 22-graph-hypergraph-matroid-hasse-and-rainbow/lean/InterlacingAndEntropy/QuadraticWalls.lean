module
public import InterlacingAndEntropy.InterlacerCriterion
public import InterlacingAndEntropy.WalshNeighbors
public import Mathlib.Tactic.FinCases

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace InterlacingAndEntropy.Examples

open Polynomial Interlacing

theorem pair_form (a b : ℝ) : monicList ![a,b] = (X - C a) * (X - C b) := by
  simp [monicList, Fin.prod_univ_two]

def half (p q : ℝ[X]) := C (1/2 : ℝ) * (p + q)

theorem no_average_root (x : ℝ) :
    0 < (half (monicList ![0,1]) (monicList ![4,5])).eval x := by
  simp [half, pair_form]
  nlinarith [sq_nonneg (2*x-5)]

theorem no_average_split :
    ¬ RealRooted 2 (half (monicList ![0,1]) (monicList ![4,5])) := by
  rintro ⟨y,_,he⟩
  have hp := no_average_root (y 0)
  rw [he, eval_list, Fin.prod_univ_two, sub_self, zero_mul] at hp
  exact lt_irrefl _ hp

theorem pair_order {a b : ℝ} (h : a ≤ b) : Monotone ![a,b] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

theorem honest_average :
    half (monicList ![-5,0]) (monicList ![1,1]) = monicList ![-1,-1/2] := by
  apply Polynomial.funext
  intro x
  simp only [half, pair_form, eval_mul, eval_add, eval_C, eval_sub, eval_X]
  ring

theorem average_beats_both :
    RealRooted 2 (half (monicList ![-5,0]) (monicList ![1,1])) ∧
    ¬ Weak (fun b : Bool => if b then ![-5,0] else ![1,1]) ∧
    (∀ x : ℝ, (half (monicList ![-5,0]) (monicList ![1,1])).IsRoot x →
      x ≤ -1/2) ∧
    (half (monicList ![-5,0]) (monicList ![1,1])).IsRoot (-1/2) ∧
    (monicList ![-5,0]).IsRoot 0 ∧ (monicList ![1,1]).IsRoot 1 ∧
    (-1/2 : ℝ) < min 0 1 := by
  rw [honest_average]
  refine ⟨⟨_, pair_order (by norm_num), rfl⟩, ?_, ?_, ?_⟩
  · intro h
    have hh := h 0 1 (by decide) false true
    norm_num at hh
  · intro x hx
    simp only [IsRoot.def, pair_form, eval_mul, eval_sub, eval_X, eval_C,
      mul_eq_zero, sub_eq_zero] at hx
    rcases hx with rfl | rfl <;> norm_num
  · norm_num [IsRoot.def, pair_form]

theorem unsigned_failure {n : ℕ} (hn : 2 ≤ n) (x : Cube.Q n) :
    (∑ i, Cube.walsh ∅ (Cube.toggle i x)) ^ 2 > (n:ℤ) := by
  rw [Cube.unsigned_eigen]
  have ht : (2:ℤ) ≤ n := by exact_mod_cast hn
  simp [Cube.walsh]
  nlinarith


theorem sign_check (x : ℝ) :
    let minus := C x - X
    let plus := C x + X
    (minus - derivative minus).eval 0 = x + 1 ∧
    (plus - derivative plus).eval 0 = x - 1 ∧ x + 1 ≠ x - 1 := by
  simp
  linarith

end InterlacingAndEntropy.Examples
