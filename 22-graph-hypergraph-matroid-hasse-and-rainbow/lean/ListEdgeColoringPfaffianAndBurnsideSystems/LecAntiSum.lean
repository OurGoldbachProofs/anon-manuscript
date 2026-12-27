import ListEdgeColoringPfaffianAndBurnsideSystems.LecAntiSign

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Anti

variable {m p : ℕ}

/-- Exact sum over the antidiagonal. The identity holds before imposing
any condition on the characteristic. -/
theorem anti_sum (p : ℕ) (d : I m ≃ Fin (2 * m)) :
    (∑ σ, term (p := p) d σ) = (m.factorial : ZMod p) * 2 ^ m * basic p d := by
  unfold term
  rw [← Finset.sum_filter]
  trans ∑ _q : Blocks m, basic p d
  · symm
    apply Finset.sum_bij (fun q _ => encode d q)
    · exact fun q _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, encode_hit d q⟩
    · exact fun _ _ _ _ he => encode_inj d he
    · intro σ hσ
      obtain ⟨q, hq⟩ := encode_surj d (Finset.mem_filter.mp hσ).2
      exact ⟨q, Finset.mem_univ _, hq⟩
    exact fun q _ => (constant_contribution p d q).symm
  rw [Finset.sum_const, Finset.card_univ, card_blocks, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]

theorem anti_nonzero_iff [Fact p.Prime] (d : I m ≃ Fin (2 * m)) :
    (∑ σ, term (p := p) d σ) ≠ 0 ↔ m < p ∧ (m = 0 ∨ p ≠ 2) := by
  rw [anti_sum, mul_ne_zero_iff, and_iff_left (basic_nonzero d), mul_ne_zero_iff]
  have hp : p.Prime := Fact.out
  have hf : (m.factorial : ZMod p) ≠ 0 ↔ m < p := by
    rw [Ne, ZMod.natCast_eq_zero_iff, hp.dvd_factorial, not_le]
  rw [hf]
  by_cases hm : m = 0
  · simp [hm]
  have h2 : (2 : ZMod p) ≠ 0 ↔ p ≠ 2 := by
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by simp, Ne, ZMod.natCast_eq_zero_iff]
    constructor
    · exact fun hn he => hn (he ▸ dvd_rfl)
    intro hn
    exact Nat.not_dvd_of_pos_of_lt (by decide) (lt_of_le_of_ne hp.two_le (Ne.symm hn))
  have hpw : (2 : ZMod p) ^ m ≠ 0 ↔ p ≠ 2 := by
    rw [← h2]
    constructor
    · exact fun hn he => hn (by rw [he, zero_pow hm])
    exact pow_ne_zero _
  rw [hpw, or_iff_right hm]

theorem anti_nonzero [Fact p.Prime] (hp : p = 2 * m + 1) (d : I m ≃ Fin (2 * m)) :
    (∑ σ, term (p := p) d σ) ≠ 0 := by
  rw [anti_nonzero_iff]
  omega

end Lec.Anti
