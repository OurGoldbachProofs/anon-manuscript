module

public import SymmetricTableauxAndCodingBounds.ParPentagonal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
noncomputable section

namespace SymmetricTableauxAndCodingBounds.Franklin


open PowerSeries PowerSeries.WithPiTopology Finset

def firstSixteen (n : ℕ) : ℤ :=
  if n = 0 ∨ n = 5 ∨ n = 7 then 1 else if n = 1 ∨ n = 2 ∨ n = 12 ∨ n = 15 then -1 else 0

lemma short_table {n : ℕ} (hn : n ≤ 15) :
    coeff n (pentagonalSeries ℤ) = firstSixteen n := by
  unfold firstSixteen
  by_cases h : n ∈ Set.range pentagonal
  · obtain ⟨m,rfl⟩ := h
    have hm : m ∈ Icc (-3 : ℤ) 3 := by
      have hi := two_mul_natCast_pentagonal m
      rw [mem_Icc]
      constructor
      · by_contra! h
        nlinarith [show (pentagonal m : ℤ) ≤ 15 by omega]
      · by_contra! h
        nlinarith [show (pentagonal m : ℤ) ≤ 15 by omega]
    rw [coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow]
    rw [mem_Icc] at hm
    obtain ⟨_,_⟩ := hm
    rw [pentagonal_def]
    interval_cases m <;> decide +kernel
  · rw [coeff_pentagonalSeries_eq_zero _ h]
    have hh (j : ℤ) : n ≠ pentagonal j := fun e => h ⟨j,e.symm⟩
    simp only [pentagonal_def] at hh
    have h₀ : n ≠ 0 := hh 0
    have h₁ : n ≠ 1 := hh 1
    have h₂ : n ≠ 2 := by have hlt := hh (-1); norm_num at hlt; exact hlt
    have h₅ : n ≠ 5 := hh 2
    have h₇ : n ≠ 7 := by have hlt := hh (-2); norm_num at hlt; exact hlt
    have h₁₂ : n ≠ 12 := hh 3
    have h₁₅ : n ≠ 15 := by have hlt := hh (-3); norm_num at hlt; exact hlt
    simp [h₀,h₁,h₂,h₅,h₇,h₁₂,h₁₅]

theorem initial_coefficients :
    (List.range 16).map (fun n => coeff n (∏' i : ℕ, (1 - X^(i+1) : ℤ⟦X⟧))) =
    [1,-1,-1,0,0,1,0,1,0,0,0,0,-1,0,0,-1] := by
  rw [pentagonal_product, ← pentagonalSeries_eq_tsum]
  exact (List.map_congr_left (fun n hn =>
    short_table (show n ≤ 15 by have := List.mem_range.mp hn; omega))).trans (by decide +kernel)

end SymmetricTableauxAndCodingBounds.Franklin
