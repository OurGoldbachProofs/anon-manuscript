module

public import GRHApplications.FareyLinear
public import GRHApplications.Totient

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApplications
noncomputable section
open Finset GRHPillars

namespace Farey

def remainder (N r b : ℕ) (α : ℝ) (q a : ℕ) : ℂ :=
  model N q a α ^ 2 - if q = r then (if a = b then model N q a α ^ 2 else 0) else 0

theorem sum_remainder {N r b : ℕ} (α : ℝ) (hr : 1 ≤ r) (hb : b ∈ residues r) :
    (∑ q ∈ Icc 1 (Nat.sqrt N), ∑ a ∈ residues q, remainder N r b α q a) =
      modelSquare N α - (if r ≤ Nat.sqrt N then model N r b α ^ 2 else 0) := by
  simp only [remainder, sum_sub_distrib, sum_ite_irrel, sum_ite_eq', sum_const_zero,
    mem_Icc, hr, true_and, hb, ↓reduceIte, modelSquare]

theorem norm_remainder {N r b q a : ℕ} {α D : ℝ} (hq : 1 ≤ q) (hu : q ≤ N)
    (ha : a ∈ residues q) (hD : 0 < D)
    (hf : ¬ (q = r ∧ a = b) → 1 / (2 * ((q:ℝ) * D)) ≤ |displacement α q a|) :
    ‖remainder N r b α q a‖ ≤ (8 * D * Real.log (3 * (N:ℝ))) ^ 2 := by
  by_cases he : q = r ∧ a = b
  · simp [remainder, he.1, he.2, sq_nonneg]
  have hn : 0 < (q:ℝ) := by exact_mod_cast hq
  have hlin := norm_linear_bound N q a α (by positivity) (hf he)
  have hr : remainder N r b α q a = model N q a α ^ 2 := by
    unfold remainder
    split_ifs <;> simp_all only [sub_zero, not_true_eq_false, and_self]
  rw [hr, norm_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [model, norm_mul]
  calc
    _ ≤ 8 * Real.log (3 * (N:ℝ)) / q * (q * D) :=
      mul_le_mul (centre_bound hq hu (mem_filter.mp ha).2) hlin (norm_nonneg _)
        ((norm_nonneg _).trans (centre_bound hq hu (mem_filter.mp ha).2))
    _ = _ := by field_simp

/-- At a fixed denominator all but at most one numerator enjoy the stronger
spacing bound. Each ordinary term costs only a logarithmic factor. -/
theorem row_bound {N Q r b q : ℕ} {α : ℝ} {v : ℤ} (hu : Q ≤ N) (hq : 1 ≤ q) (hqQ : q ≤ Q)
    (hr : r ≤ 2 * Q) (hb : b ∈ residues r)
    (hc : |α - (b:ℝ)/r - v| ≤ 1 / (2 * (Q:ℝ) * r)) :
    ‖∑ a ∈ residues q, remainder N r b α q a‖ ≤
      320 * (Q:ℝ)^2 * Real.log (3 * (N:ℝ))^2 := by
  have hQ : (1:ℝ) ≤ Q := by exact_mod_cast hq.trans hqQ
  have hQ0 : (0:ℝ) < Q := zero_lt_one.trans_le hQ
  let close := fun a => |displacement α q a| < 1 / (2 * (q:ℝ))
  let f := fun a => ‖remainder N r b α q a‖
  have h₁ : (∑ a ∈ residues q with close a, f a) ≤
      (8 * (2 * (Q:ℝ)) * Real.log (3 * (N:ℝ))) ^ 2 := by
    refine (sum_le_card_nsmul _ f ((8 * (2 * (Q:ℝ)) * Real.log (3 * (N:ℝ))) ^ 2) ?_).trans ?_
    · intro a ha
      have ha' := (mem_filter.mp ha).1
      apply norm_remainder hq (hqQ.trans hu) ha' (by positivity)
      intro he
      rw [show 2 * ((q:ℝ) * (2 * Q)) = 4 * q * Q by ring]
      exact separated hqQ hr ha' hb he _ hc
    · rw [nsmul_eq_mul]
      exact mul_le_of_le_one_left (sq_nonneg _) (by rw [Nat.cast_le_one]; exact unique_near α q)
  have h₂ : (∑ a ∈ residues q with ¬close a, f a) ≤
      (Q:ℝ)^2 * (8 * 1 * Real.log (3 * (N:ℝ))) ^ 2 := by
    refine (sum_le_card_nsmul _ f ((8 * 1 * Real.log (3 * (N:ℝ))) ^ 2) ?_).trans ?_
    · intro a ha
      obtain ⟨ha, hn⟩ := mem_filter.mp ha
      apply norm_remainder hq (hqQ.trans hu) ha zero_lt_one
      intro _
      rw [mul_one]
      exact le_of_not_gt hn
    · have hl : (residues q).card ≤ q := (card_filter_le _ _).trans_eq (card_range q)
      have hm : ((residues q).filter fun a => ¬close a).card ≤ Q :=
        (card_filter_le _ _).trans (hl.trans hqQ)
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hm).trans (le_self_pow₀ hQ (by decide)))
        (sq_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  change (∑ a ∈ residues q, f a) ≤ _
  rw [← sum_filter_add_sum_filter_not _ close f]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

end Farey

/-- A single reduced Dirichlet approximant captures the large model term.
All other models together cost at most a constant times Q³ log²(3N), with
Q the integer square root of N. -/
theorem farey_model (N : ℕ) (hN : 16 ≤ N) (α : ℝ) :
    ∃ (r b : ℕ) (k : ℤ), 1 ≤ r ∧ r ≤ 2 * Nat.sqrt N ∧ b ∈ residues r ∧
      |α - (b:ℝ)/r - k| ≤ 1 / (2 * (Nat.sqrt N : ℝ) * r) ∧
      ‖modelSquare N α - (if r ≤ Nat.sqrt N then model N r b α ^ 2 else 0)‖ ≤
        100000 * (Nat.sqrt N : ℝ)^3 * Real.log (3 * (N:ℝ))^2 := by
  have hQ := Nat.sqrt_pos.mpr (show 0 < N by omega)
  obtain ⟨r, b, k, hr, hu, hb, hc⟩ := Farey.approximate α hQ
  refine ⟨r, b, k, hr, hu, hb, hc, ?_⟩
  rw [← Farey.sum_remainder α hr hb]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _
    (fun q hq => Farey.row_bound (Nat.sqrt_le_self N)
      (mem_Icc.mp hq).1 (mem_Icc.mp hq).2 hu hb hc)).trans ?_)
  rw [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  calc
    _ = 320 * (Nat.sqrt N : ℝ)^3 * Real.log (3 * (N:ℝ))^2 := by ring
    _ ≤ _ := by gcongr; norm_num

end
end GRHApplications
