import NoetherCalogeroMoserAndBrauerObstructions.NcmCCoefficients

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions.Cyclic

noncomputable section

open IntermediateField

variable (L : Type*) [Field L] [Algebra ℚ L]

variable {E : Type*} [Field E] [Algebra L E]

/-- Separate the identity term of a twisted trace. This proof uses no
basis of L over ℚ and no division by a group order. -/
theorem isolateTrace (K : IntermediateField L E) (s : Finset (L ≃ₐ[ℚ] L))
    (g : (L ≃ₐ[ℚ] L) → E) (hs : (1 : L ≃ₐ[ℚ] L) ∈ s)
    (h : ∀ a : L, (∑ σ ∈ s, algebraMap L E (σ a) * g σ) ∈ K) : g 1 ∈ K := by
  classical
  induction s using Finset.strongInductionOn generalizing g with
  | _ s ih =>
    by_cases hs' : ∀ σ ∈ s, σ = 1
    · have h1 := h 1
      have ht : s = {1} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hs,hs'⟩
      simpa [ht] using h1
    push Not at hs'
    obtain ⟨τ,hτ,ht⟩ := hs'
    obtain ⟨b,hb⟩ : ∃ b : L, τ b ≠ b := by
      by_contra! he
      exact ht (AlgEquiv.ext he)
    let d := fun σ : L ≃ₐ[ℚ] L => algebraMap L E (σ b - τ b) * g σ
    have hd (a : L) : (∑ σ ∈ s.erase τ, algebraMap L E (σ a) * d σ) ∈ K := by
      have h0 : algebraMap L E (τ a) * d τ = 0 := by simp [d]
      rw [← add_zero (∑ σ ∈ s.erase τ, algebraMap L E (σ a) * d σ), ← h0,
        Finset.sum_erase_add _ (fun σ => algebraMap L E (σ a) * d σ) hτ]
      have hi := K.sub_mem (h (a*b)) (K.mul_mem (K.algebraMap_mem (τ b)) (h a))
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib] at hi
      convert hi using 1
      apply Finset.sum_congr rfl
      intro σ _
      simp only [d, map_sub, map_mul]
      ring
    have hh := ih _ (Finset.erase_ssubset hτ) d (Finset.mem_erase.mpr ⟨Ne.symm ht,hs⟩) hd
    change algebraMap L E (b - τ b) * g 1 ∈ K at hh
    have hh' := K.div_mem hh (K.algebraMap_mem (b - τ b))
    rwa [mul_div_cancel_left₀ _
      ((map_ne_zero_iff _ (algebraMap L E).injective).mpr (sub_ne_zero.mpr hb.symm))] at hh'

end

end NoetherCalogeroMoserAndBrauerObstructions.Cyclic
