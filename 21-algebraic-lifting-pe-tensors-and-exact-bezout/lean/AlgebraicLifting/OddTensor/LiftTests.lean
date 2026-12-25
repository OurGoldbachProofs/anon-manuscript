import AlgebraicLifting.OddTensor.LiftRestriction
import AlgebraicLifting.OddTensor.LiftShear

/-! # Tests on lines, planes and triples -/

noncomputable section

namespace AlgebraicLifting.OddTensor.Lift

open Polynomial Matrix

variable {p n : ℕ} [Fact p.Prime]

variable {H K : Square n (ZMod p)[X]}

theorem odd_diagonal (hp : 3 ≤ p) (hn : Odd n) (h : Admissible H K) (i : Fin n) :
    derivative (H i i) = 0 := by
  have one := alternating_restrict hp h.test (fun _ : Fin 1 => i)
    (Function.injective_of_subsingleton _) (Nat.odd_iff.mp hn)
  simpa [det_fin_one, skew_diag hp h.skew] using one 0 (fun _ _ => by simp)

theorem odd_stationary (hp : 3 ≤ p) (hn : Odd n) (h : Admissible H K) :
    Stationary H := by
  intro i j
  by_cases hij : i = j
  · subst j
    exact odd_diagonal hp hn h i
  have e := odd_diagonal hp hn (h.shear_test hij 1) i
  rw [shear_diag, map_one, one_mul, one_mul, one_mul, h.symm.apply i j,
    derivative_add, derivative_add, derivative_add, odd_diagonal hp hn h i,
    odd_diagonal hp hn h j, zero_add, add_zero, ← two_mul] at e
  exact (mul_eq_zero.mp e).resolve_left (two_ne hp)

theorem plane_identity (hp : 3 ≤ p) (hn : Even n) (h : Admissible H K)
    {i j : Fin n} (hij : i ≠ j) (x : ZMod p) :
    derivative (minor H i j i j + (K i j + C x) ^ 2) = 0 := by
  let f : Fin 2 → Fin n := ![i,j]
  have hf : Function.Injective f := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [f, hij, hij.symm]
  have test := alternating_restrict hp h.test f hf (Nat.even_iff.mp hn)
  let A : Square 2 (ZMod p) := !![0,x; -x,0]
  have ha : Alternating A := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [A]
  have eq : (A.map C + (H + K).submatrix f f).det =
      minor H i j i j + (K i j + C x) ^ 2 := by
    rw [det_fin_two]
    simp only [Matrix.add_apply, Matrix.map_apply, Matrix.submatrix_apply]
    simp [A, f, minor, h.symm.apply i j, h.skew i j, skew_diag hp h.skew]
    ring
  rw [← eq]
  exact test A ha

theorem even_stationary (hp : 3 ≤ p) (hn : Even n) (h : Admissible H K) :
    Stationary K := by
  intro i j
  by_cases hij : i = j
  · subst j
    rw [skew_diag hp h.skew, map_zero]
  have e := plane_identity hp hn h hij 1
  have f := plane_identity hp hn h hij 0
  apply (mul_eq_zero.mp (show 2 * derivative (K i j) = 0 from ?_)).resolve_left (two_ne hp)
  simp only [pow_two, derivative_add, derivative_mul, derivative_one, map_one, map_zero,
    add_zero] at e f
  linear_combination e - f

theorem plane_minor (hp : 3 ≤ p) (hn : Even n) (h : Admissible H K) (i j : Fin n) :
    derivative (minor H i j i j) = 0 := by
  by_cases hij : i = j
  · subst j
    simp [minor]
  have e := plane_identity hp hn h hij 0
  simpa [pow_two, even_stationary hp hn h i j] using e

theorem triple_formula (hp : 3 ≤ p) (h : Admissible H K)
    (i j k : Fin n) :
    let f : Fin 3 → Fin n := ![i,j,k]
    let A : Square 3 (ZMod p) := !![0,1,0; -1,0,0; 0,0,0]
    let M := (H + K).submatrix f f
    (A.map C + M).det - ((-A).map C + M).det =
      4 * (K j k * H i k + K k i * H j k + K i j * H k k) := by
  dsimp only
  rw [det_fin_three, det_fin_three]
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.map_apply, Matrix.submatrix_apply]
  simp [h.symm.apply i j, h.symm.apply i k, h.symm.apply j k, h.skew i j, h.skew i k,
    h.skew j k, skew_diag hp h.skew]
  ring

theorem triple_wedge (hp : 3 ≤ p) (hn : Odd n) (h : Admissible H K)
    (i j k : Fin n) : wedge (K.map derivative) (H.col k) i j k = 0 := by
  by_cases hij : i = j
  · subst j
    simp [wedge, h.skew i k, skew_diag hp h.skew]
  by_cases hik : i = k
  · subst k
    simp [wedge, h.skew i j, skew_diag hp h.skew]
  by_cases hjk : j = k
  · subst k
    simp [wedge, h.skew i j, skew_diag hp h.skew]
  let f : Fin 3 → Fin n := ![i,j,k]
  have hf : Function.Injective f := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [f, hij, hik, hjk, Ne.symm hij, Ne.symm hik, Ne.symm hjk]
  have test := alternating_restrict hp h.test f hf (Nat.odd_iff.mp hn)
  let A : Square 3 (ZMod p) := !![0,1,0; -1,0,0; 0,0,0]
  have ha : Alternating A := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [A]
  have ha' : Alternating (-A) := by
    intro a b
    rw [Matrix.neg_apply, Matrix.neg_apply, ha a b]
  have eq := congrArg derivative (triple_formula hp h i j k)
  rw [derivative_sub, test A ha, test (-A) ha', sub_zero, show (4 : (ZMod p)[X]) = 2 * 2 by
    norm_num] at eq
  have hh := odd_stationary hp hn h
  simp only [derivative_mul, derivative_add, hh i k, hh j k, hh k k, derivative_ofNat,
    zero_mul, mul_zero, zero_add, add_zero] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_left (mul_ne_zero (two_ne hp) (two_ne hp))

end AlgebraicLifting.OddTensor.Lift
