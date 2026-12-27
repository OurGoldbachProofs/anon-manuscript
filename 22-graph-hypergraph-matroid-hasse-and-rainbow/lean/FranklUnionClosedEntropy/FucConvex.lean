/-
Adapted from Jing Qian's single-stage posterior resampling proof.
Copyright (c) 2026 Jing Qian. Released under the MIT license in LICENSE.
See the accompanying report for changes to the parameters and certificates.
-/
import FranklUnionClosedEntropy.FucWitness

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true
set_option maxHeartbeats 1600000

namespace FranklUnionClosedEntropy

lemma PredBound.symm {t v : Fin 4 → ℝ} (h : PredBound t v) : PredBound v t := by
  intro r hr
  let r' : Fin 4 → ℝ := fun k => match k.val with
    | 0 => r 0 | 1 => r 2 | 2 => r 1 | _ => r 3
  have hr' : ∀ k, 0 < r' k ∧ r' k < 1 := fun k => by fin_cases k <;> exact hr _
  have hle := h r' hr'
  have heq : ∑ c : Fin 6, B_cell v t c * geomPred r c =
      ∑ c : Fin 6, B_cell t v c * geomPred r' c := by
    have hg0 : geomPred r 0 = geomPred r' 0 := by
      unfold geomPred; congr 1
      simp [Fin.prod_univ_four, predFactor, cellBit, r', -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    have hg1 : geomPred r 1 = geomPred r' 1 := by
      unfold geomPred; congr 1
      simp [Fin.prod_univ_four, predFactor, cellBit, r', -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    have hg2 : geomPred r 2 = geomPred r' 3 := by
      unfold geomPred; congr 1
      simp [Fin.prod_univ_four, predFactor, cellBit, r', -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    have hg3 : geomPred r 3 = geomPred r' 2 := by
      unfold geomPred; congr 1
      simp [Fin.prod_univ_four, predFactor, cellBit, r', -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    have hg4 : geomPred r 4 = geomPred r' 4 := by
      unfold geomPred; congr 1
      simp [Fin.prod_univ_four, predFactor, cellBit, r', -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    have hg5 : geomPred r 5 = geomPred r' 5 := by
      unfold geomPred; congr 1
      simp [Fin.prod_univ_four, predFactor, cellBit, r', -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    simp [Fin.sum_univ_six, B_cell, hg0, hg1, hg2, hg3, hg4, hg5]
    ring
  linarith

lemma PredBound.swapLeft {t v : Fin 4 → ℝ} (h : PredBound t v) : PredBound (swapMid t) v := by
  intro r hr
  let r' : Fin 4 → ℝ := fun k => match k.val with
    | 0 => r 2 | 1 => r 3 | 2 => r 0 | _ => r 1
  have hr' : ∀ k, 0 < r' k ∧ r' k < 1 := fun k => by fin_cases k <;> exact hr _
  have hle := h r' hr'
  have heq : ∑ c : Fin 6, B_cell (swapMid t) v c * geomPred r c =
      ∑ c : Fin 6, B_cell t v c * geomPred r' c := by
    have hg0 : geomPred r 0 = geomPred r' 0 := by
      unfold geomPred; congr 1; simp [Fin.prod_univ_four, predFactor, cellBit, r']; ring
    have hg1 : geomPred r 1 = geomPred r' 3 := by
      unfold geomPred; congr 1; simp [Fin.prod_univ_four, predFactor, cellBit, r']; ring
    have hg2 : geomPred r 2 = geomPred r' 4 := by
      unfold geomPred; congr 1; simp [Fin.prod_univ_four, predFactor, cellBit, r']; ring
    have hg3 : geomPred r 3 = geomPred r' 1 := by
      unfold geomPred; congr 1; simp [Fin.prod_univ_four, predFactor, cellBit, r']; ring
    have hg4 : geomPred r 4 = geomPred r' 2 := by
      unfold geomPred; congr 1; simp [Fin.prod_univ_four, predFactor, cellBit, r']; ring
    have hg5 : geomPred r 5 = geomPred r' 5 := by
      unfold geomPred; congr 1; simp [Fin.prod_univ_four, predFactor, cellBit, r']; ring
    simp [Fin.sum_univ_six, B_cell, swapMid, hg0, hg1, hg2, hg3, hg4, hg5]
    ring
  linarith

lemma PredBound.swapRight {t v : Fin 4 → ℝ} (h : PredBound t v) : PredBound t (swapMid v) :=
  (h.symm.swapLeft).symm

theorem PredBound_convex_combo {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : ι → Fin 4 → ℝ) (w : κ → Fin 4 → ℝ)
    (α : ι → ℝ) (β : κ → ℝ)
    (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∑ i, α i = 1)
    (hβ0 : ∀ j, 0 ≤ β j) (hβ1 : ∑ j, β j = 1)
    (hpair : ∀ i j, PredBound (u i) (w j)) :
    PredBound (fun s => ∑ i, α i * u i s) (fun s => ∑ j, β j * w j s) := by
  intro r hr
  have hbilin : ∀ c : Fin 6,
      B_cell (fun s => ∑ i, α i * u i s) (fun s => ∑ j, β j * w j s) c =
      ∑ i, ∑ j, α i * β j * B_cell (u i) (w j) c := by
    intro c
    have hprod : ∀ a b : Fin 4,
        (∑ i, α i * u i a) * (∑ j, β j * w j b) =
        ∑ i, ∑ j, α i * β j * (u i a * w j b) := by
      intro a b
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    fin_cases c
    · simp only [B_cell]; exact hprod 0 0
    · simp only [B_cell]; exact hprod 1 1
    · simp only [B_cell]; exact hprod 1 2
    · simp only [B_cell]; exact hprod 2 1
    · simp only [B_cell]; exact hprod 2 2
    · simp only [B_cell]
      have h1 := hprod 3 1; have h2 := hprod 3 2; have h3 := hprod 3 3
      have h4 := hprod 1 3; have h5 := hprod 2 3
      have hexp : (∑ i, α i * u i 3) * ((∑ j, β j * w j 1) + (∑ j, β j * w j 2) + (∑ j, β j * w j 3)) +
          ((∑ i, α i * u i 1) + (∑ i, α i * u i 2)) * (∑ j, β j * w j 3) =
          (∑ i, α i * u i 3) * (∑ j, β j * w j 1) + (∑ i, α i * u i 3) * (∑ j, β j * w j 2) +
          (∑ i, α i * u i 3) * (∑ j, β j * w j 3) + (∑ i, α i * u i 1) * (∑ j, β j * w j 3) +
          (∑ i, α i * u i 2) * (∑ j, β j * w j 3) := by ring
      rw [hexp, h1, h2, h3, h4, h5]
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hbilin, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hswap : (∑ i, ∑ c : Fin 6, ∑ j, α i * β j * B_cell (u i) (w j) c * geomPred r c) =
      ∑ i, ∑ j, α i * β j * (∑ c : Fin 6, B_cell (u i) (w j) c * geomPred r c) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => by ring
  rw [hswap]
  calc ∑ i, ∑ j, α i * β j * (∑ c : Fin 6, B_cell (u i) (w j) c * geomPred r c)
      ≤ ∑ i, ∑ j, α i * β j * 1 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        exact mul_le_mul_of_nonneg_left (hpair i j r hr) (mul_nonneg (hα0 i) (hβ0 j))
    _ = 1 := by
        simp_rw [mul_one, ← Finset.mul_sum, hβ1, mul_one, hα1]

end FranklUnionClosedEntropy
