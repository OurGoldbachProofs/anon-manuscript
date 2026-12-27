module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
public import Mathlib.Tactic.FinCases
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
namespace ExpandersDiscrepancyAndTucker.Disc

open Matrix

variable {I : Type*} [Fintype I] [DecidableEq I] {H : Matrix I I ℝ}

theorem orthogonal_energy
    (h : H * Hᵀ = (Fintype.card I : ℝ) • (1 : Matrix I I ℝ)) (x : I → ℝ) :
    ∑ i, (H *ᵥ x) i ^ 2 = (Fintype.card I : ℝ) * ∑ i, x i ^ 2 := by
  cases isEmpty_or_nonempty I with
  | inl he => simp
  | inr hn =>
    have hp : (Fintype.card I : ℝ) ≠ 0 := by positivity
    have rev : (Fintype.card I : ℝ)⁻¹ • Hᵀ * H = 1 := by
      rw [mul_eq_one_comm, Matrix.mul_smul, h, inv_smul_smul₀ hp]
    rw [Matrix.smul_mul, inv_smul_eq_iff₀ hp] at rev
    simp only [pow_two]
    change (H *ᵥ x) ⬝ᵥ (H *ᵥ x) = _ * (x ⬝ᵥ x)
    rw [← dotProduct_transpose_mulVec H x (H *ᵥ x), mulVec_mulVec, rev,
        smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]

/-- Lindsey's rectangle estimate needs row orthogonality alone. -/
theorem lindsey (h : H * Hᵀ = (Fintype.card I : ℝ) • (1 : Matrix I I ℝ))
    (s t : Finset I) :
    |∑ i ∈ s, ∑ j ∈ t, H i j| ≤ Real.sqrt (Fintype.card I * (s.card : ℝ) * t.card) := by
  let x : I → ℝ := fun i => if i ∈ t then 1 else 0
  have e : ∑ i, (H *ᵥ x) i ^ 2 = (Fintype.card I : ℝ) * t.card := by
    rw [orthogonal_energy h]
    simp [x, ite_pow]
  have r (i : I) : ∑ j ∈ t, H i j = (H *ᵥ x) i := by
    simp [Matrix.mulVec, dotProduct, x]
  simp_rw [r]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  have b := sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (H *ᵥ x)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at b
  refine b.trans ?_
  rw [mul_comm (Fintype.card I : ℝ), mul_assoc, ← e]
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ s)
    (fun _ _ _ => sq_nonneg _)) (Nat.cast_nonneg _)

theorem hadamard_discrepancy [Nonempty I]
    (h : H * Hᵀ = (Fintype.card I : ℝ) • (1 : Matrix I I ℝ))
    {x : I → ℝ} (hx : ∀ i, |x i| = 1) :
    ∃ i, Real.sqrt (Fintype.card I) ≤ |(H *ᵥ x) i| := by
  by_contra! hbad
  have b := sum_lt_sum_of_nonempty (univ_nonempty (α := I))
    (f := fun i => (H *ᵥ x) i ^ 2) (g := fun _ => (Fintype.card I : ℝ))
    (fun i _ => by simpa only [sq_abs] using (Real.lt_sqrt (abs_nonneg _)).mp (hbad i))
  have he (i : I) : x i ^ 2 = 1 := by rw [← sq_abs, hx, one_pow]
  simp [orthogonal_energy h, he] at b

/-- The two blocks of each row together force set discrepancy. -/
theorem hadamard_blocks [Nonempty I]
    (h : H * Hᵀ = (Fintype.card I : ℝ) • (1 : Matrix I I ℝ))
    (hs : ∀ i j, |H i j| = 1) {x : I → ℝ} (hx : ∀ i, |x i| = 1) :
    ∃ i b, |b| = (1 : ℝ) ∧ Real.sqrt (Fintype.card I) / 2 ≤
      |∑ j with H i j = b, x j| := by
  obtain ⟨i, hi⟩ := hadamard_discrepancy h hx
  have eq : (H *ᵥ x) i = (∑ j with H i j = 1, x j) - ∑ j with H i j = -1, x j := by
    rw [sum_filter, sum_filter, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rcases (abs_eq zero_le_one).mp (hs i j) with a | a <;> norm_num [a]
  rw [eq] at hi
  have hb := hi.trans (abs_sub _ _)
  by_cases ht : Real.sqrt (Fintype.card I) / 2 ≤ |∑ j with H i j = 1, x j|
  · exact ⟨i, 1, abs_one, ht⟩
  · exact ⟨i, -1, by norm_num, by linarith⟩

/-- A column flip can annihilate all discrepancies of the positive blocks. -/
theorem incidence_obstruction :
    ∃ (A : Matrix (Fin 4) (Fin 4) ℝ) (y : Fin 4 → ℝ),
    (∀ i j, |A i j| = 1) ∧ A * Aᵀ = (4 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) ∧
    (∀ i, |y i| = 1) ∧ (∀ i, ∑ j, (A i j + 1) / 2 * y j = 0) ∧
    ∀ i, (A *ᵥ y) i = -2 := by
  let y : Fin 4 → ℝ := fun j => if j = 3 then -1 else 1
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => (if i = j then 1 else -1) * y j
  refine ⟨A, y, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    simp [A, y, apply_ite abs]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, y, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ]
  · intro i
    simp [y, apply_ite abs]
  · intro i
    fin_cases i <;> norm_num [A, y, Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> norm_num [A,y,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]

omit [DecidableEq I] in
/-- For arbitrary subcollections chosen after the signing, every signed
row has a subcollection whose sum has modulus at least n/2. -/
theorem signed_subcollection (hs : ∀ i j, |H i j| = 1)
    {x : I → ℝ} (hx : ∀ j, |x j| = 1) (i : I) :
    ∃ s : Finset I, (Fintype.card I : ℝ) / 2 ≤ |∑ j ∈ s, x j * H i j| := by
  let u (j : I) := x j * H i j
  have he (j : I) : u j = 1 ∨ u j = -1 :=
    (abs_eq zero_le_one).mp (by simp [u, abs_mul,hx,hs])
  let S := univ.filter fun j => u j = 1
  let T := univ.filter fun j => u j = -1
  have eq : (∑ j ∈ S, u j) - (∑ j ∈ T, u j) = (Fintype.card I : ℝ) := by
    unfold S T
    rw [sum_filter,sum_filter,← sum_sub_distrib]
    calc
      _ = ∑ _j : I, (1 : ℝ) := by
        apply sum_congr rfl
        intro j _
        rcases he j with a|a <;> norm_num [a]
      _ = _ := by simp
  by_cases h : Fintype.card I / 2 ≤ |∑ j ∈ S, u j|
  · exact ⟨S,h⟩
  · refine ⟨T, ?_⟩
    change (Fintype.card I : ℝ) / 2 ≤ |∑ j ∈ T, u j|
    linarith [le_abs_self (∑ j ∈ S, u j), neg_le_abs (∑ j ∈ T, u j)]

omit [DecidableEq I] in
lemma signing_total_even (hn : Even (Fintype.card I))
    {x : I → ℝ} (hx : ∀ i, |x i| = 1) :
    (∑ i, x i) = 0 ∨ 2 ≤ |∑ i, x i| := by
  let S := univ.filter fun i => x i = 1
  have e : ∑ i, x i = 2 * (S.card : ℝ) - Fintype.card I := by
    calc
      _ = ∑ i, (2 * (if x i = 1 then (1 : ℝ) else 0) - 1) := by
        apply sum_congr rfl
        intro i _
        rcases (abs_eq zero_le_one).mp (hx i) with h|h <;> norm_num [h]
      _ = _ := by rw [sum_sub_distrib, ← mul_sum, sum_boole]; simp [S]
  obtain ⟨m,hm⟩ := hn
  rw [e,hm, Nat.cast_add]
  rcases lt_trichotomy S.card m with h|h|h
  · have b : (S.card : ℝ) + 1 ≤ m := by exact_mod_cast h
    right; exact le_trans (by linarith) (neg_le_abs _)
  · left; rw [h]; ring
  · have b : (m : ℝ) + 1 ≤ S.card := by exact_mod_cast h
    right; exact le_trans (by linarith) (le_abs_self _)

/-- The positive incidence conclusion does hold in even order with an
all-positive column. Apply the energy identity after shifting this column. -/
theorem positive_column [Nonempty I] (hn : Even (Fintype.card I))
    (h : H * Hᵀ = (Fintype.card I : ℝ) • (1 : Matrix I I ℝ))
    {j : I} (hj : ∀ i, H i j = 1) {x : I → ℝ} (hx : ∀ k, |x k| = 1) :
    ∃ i, Real.sqrt (Fintype.card I) / 2 ≤ |∑ k, (H i k + 1) / 2 * x k| := by
  let s := ∑ k, x k
  let y (k : I) := x k + if k = j then s else 0
  have b : 1 ≤ y j ^ 2 := by
    have hw : 1 ≤ |y j| := by
      rcases signing_total_even hn hx with hz|hz
      · simp [y,s,hz,hx]
      · have e : y j - x j = s := by simp [y]
        have u := abs_sub (y j) (x j)
        rw [e,hx] at u
        unfold s at u; linarith
    simpa only [one_pow,sq_abs] using pow_le_pow_left₀ zero_le_one hw 2
  have a : (Fintype.card I : ℝ) ≤ ∑ k, (y k)^2 := by
    rw [show (Fintype.card I : ℝ) = ∑ _k : I, (1 : ℝ) by simp]
    apply sum_le_sum
    intro k _
    by_cases eq : k = j
    · subst k; exact b
    · rw [← sq_abs]; simp [y,eq,hx]
  have eq (i : I) : (H *ᵥ y) i = 2 * ∑ k, (H i k + 1) / 2 * x k := by
    simp only [Matrix.mulVec, dotProduct, y, mul_add, sum_add_distrib, mul_ite, mul_zero,
      sum_ite_eq', mem_univ, ↓reduceIte,hj,one_mul]
    unfold s
    rw [← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro k _; ring
  by_contra! bad
  have u := sum_lt_sum_of_nonempty (univ_nonempty (α := I))
    (f := fun i => (H *ᵥ y) i ^ 2) (g := fun _ => (Fintype.card I : ℝ))
    (fun i _ => by
      rw [← sq_abs,← Real.lt_sqrt (abs_nonneg _),eq,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith [bad i])
  rw [orthogonal_energy h,sum_const,card_univ,nsmul_eq_mul] at u
  exact u.not_ge (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg _))

end ExpandersDiscrepancyAndTucker.Disc
