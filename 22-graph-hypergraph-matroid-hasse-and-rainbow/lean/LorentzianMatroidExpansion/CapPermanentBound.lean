module
public import LorentzianMatroidExpansion.CapPermanent
public import Mathlib.Analysis.MeanInequalities

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace LorentzianMatroidExpansion.Capacity

open Finset
variable {I : Type} [Fintype I]

/-- Fractional matching data. -/
structure Transport (P : Matrix I I ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ P i j
  rows : ∀ i, ∑ j, P i j = 1
  columns : ∀ j, ∑ i, P i j = 1

def gain (M P : Matrix I I ℝ) : ℝ :=
  ∏ i, ∏ j, (M i j / P i j) ^ P i j

variable {M P : Matrix I I ℝ}

theorem gain_nonneg (hm : ∀ i j, 0 ≤ M i j) (hp : Transport P) : 0 ≤ gain M P :=
  prod_nonneg fun i _ => prod_nonneg fun j _ =>
    Real.rpow_nonneg (div_nonneg (hm i j) (hp.nonneg i j)) _

theorem gain_self (hp : Transport P) : gain P P = 1 := by
  apply prod_eq_one
  intro i _
  apply prod_eq_one
  intro j _
  rcases (hp.nonneg i j).eq_or_lt with h | h
  · rw [← h, Real.rpow_zero]
  · rw [div_self h.ne', Real.one_rpow]

theorem row_bound (hm : ∀ i j, 0 ≤ M i j) (hp : Transport P)
    (x : Vec I) (hx : ∀ j, 0 < x j) (i : I) :
    (∏ j, (M i j / P i j)^P i j * (x j)^P i j) ≤ ∑ j, x j * M i j := by
  let z := fun j => (M i j / P i j) * x j
  have hz : ∀ j ∈ univ, 0 ≤ z j := fun j _ =>
    mul_nonneg (div_nonneg (hm i j) (hp.nonneg i j)) (hx j).le
  have h := Real.geom_mean_le_arith_mean_weighted univ (P i) z
    (fun j _ => hp.nonneg i j) (hp.rows i) hz
  calc
    _ = ∏ j, z j ^ P i j := by
      apply prod_congr rfl
      intro j _
      exact (Real.mul_rpow (div_nonneg (hm i j) (hp.nonneg i j)) (hx j).le).symm
    _ ≤ ∑ j, P i j * z j := h
    _ ≤ _ := by
      apply sum_le_sum
      intro j _
      rcases (hp.nonneg i j).eq_or_lt with he | he
      · rw [← he, zero_mul]
        exact mul_nonneg (hx j).le (hm i j)
      · unfold z
        rw [← mul_assoc, mul_div_cancel₀ _ he.ne', mul_comm]

theorem product_bound (hm : ∀ i j, 0 ≤ M i j) (hp : Transport P)
    (x : Vec I) (hx : ∀ j, 0 < x j) :
    gain M P * (∏ j, x j) ≤ ∏ i, ∑ j, x j * M i j := by
  have hcol : (∏ i, ∏ j, (x j) ^ P i j) = ∏ j, x j := by
    rw [prod_comm]
    apply prod_congr rfl
    intro j _
    rw [← Real.rpow_sum_of_pos (hx j), hp.columns, Real.rpow_one]
  rw [← hcol]
  unfold gain
  simp only [← prod_mul_distrib]
  apply prod_le_prod₀ _ (fun i _ => row_bound hm hp x hx i)
  exact fun i _ => prod_nonneg fun j _ => mul_nonneg
    (Real.rpow_nonneg (div_nonneg (hm i j) (hp.nonneg i j)) _) (Real.rpow_nonneg (hx j).le _)

variable [DecidableEq I]

/-- Weighted perfect matching lower bound from any fractional perfect matching.
Zero mass at a zero entry is allowed. -/
theorem weighted_permanent (hm : ∀ i j, 0 ≤ M i j) (hp : Transport P) :
    gain M P * (Nat.factorial (Fintype.card I) : ℝ) /
      (Fintype.card I : ℝ)^(Fintype.card I) ≤ M.permanent := by
  rw [← permanent_pull]
  apply lorentzian_gurvits ((distinct_lorentzian _).change (fun j i => hm i j))
    (gain_nonneg hm hp)
  intro x hx
  rw [pull_value]
  exact product_bound hm hp x hx

theorem van_der_waerden (hm : Transport M) :
    (Nat.factorial (Fintype.card I) : ℝ) /
      (Fintype.card I : ℝ)^(Fintype.card I) ≤ M.permanent := by
  have h := weighted_permanent hm.nonneg hm
  rw [gain_self hm, one_mul] at h
  exact h

theorem positive_matching (hm : ∀ i j, 0 ≤ M i j) (hp : Transport P)
    (hs : ∀ i j, 0 < P i j → 0 < M i j) :
    ∃ σ : Equiv.Perm I, ∀ j, 0 < M (σ j) j := by
  have hg : 0 < gain M P := by
    apply prod_pos
    intro i _
    apply prod_pos
    intro j _
    rcases (hp.nonneg i j).eq_or_lt with h | h
    · rw [← h, Real.rpow_zero]
      exact one_pos
    exact Real.rpow_pos_of_pos (div_pos (hs i j h) h) _
  have hpos : 0 < M.permanent :=
    lt_of_lt_of_le (div_pos (mul_pos hg (Nat.cast_pos.mpr (Nat.factorial_pos _)))
      (scale_pos _)) (weighted_permanent hm hp)
  obtain ⟨σ, _, hσ⟩ := (sum_pos_iff_of_nonneg
    (fun (σ : Equiv.Perm I) _ => prod_nonneg (fun j _ => hm (σ j) j))).mp hpos
  refine ⟨σ, fun j => (hm _ _).lt_of_ne ?_⟩
  intro h
  exact hσ.ne' (prod_eq_zero (mem_univ j) h.symm)

def constantMatrix (I : Type) [Fintype I] : Matrix I I ℝ :=
  Matrix.of (fun _ _ => (Fintype.card I : ℝ)⁻¹)

theorem sharp :
    Transport (constantMatrix I) ∧ (constantMatrix I).permanent =
      (Nat.factorial (Fintype.card I) : ℝ) / (Fintype.card I : ℝ)^(Fintype.card I) := by
  constructor
  · have hs (i : I) : (Fintype.card I : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)).ne'
    refine ⟨fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _), ?_, ?_⟩
    · intro i
      simp [constantMatrix, hs i]
    · intro i
      simp [constantMatrix, hs i]
  · simp [constantMatrix, Matrix.permanent, Fintype.card_perm, div_eq_mul_inv]

end LorentzianMatroidExpansion.Capacity
