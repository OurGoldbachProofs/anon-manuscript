import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbEisenFactor

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Eisen


theorem cubic_zero {K : Type*} [Field K] {A R S : K}
    (hc : ¬∃ c : K, c^3 = A) (h : R^3 + A*S^3 = 0) : R = 0 ∧ S = 0 := by
  by_cases hs : S = 0
  · exact ⟨by simpa [hs] using h, hs⟩
  exfalso
  apply hc
  refine ⟨-R/S, ?_⟩
  rw [div_pow, div_eq_iff (pow_ne_zero _ hs)]
  linear_combination -h

variable {p : ℕ} [Fact p.Prime] {π A F H R S : E}

theorem cubic_order (hn : π.norm = p) (ρ : E →+* ZMod p)
    (hρ : ∀ z, ρ z = 0 ↔ π ∣ z) (hc : ¬∃ c : ZMod p, c^3 = ρ A)
    (R S : E) : 3 ∣ multiplicity π (R^3 + A*S^3) := by
  have hp := primeNorm hn
  induction h : multiplicity π (R^3 + A*S^3) using Nat.strong_induction_on generalizing R S with
  | ind n ih =>
    by_cases hz : R^3 + A*S^3 = 0
    · rw [← h, hz, multiplicity_zero_right]
      exact dvd_zero _
    by_cases hd : π ∣ R^3 + A*S^3
    · have h0 := (hρ _).mpr hd
      rw [map_add, map_mul, map_pow, map_pow] at h0
      obtain ⟨hr,hs⟩ := cubic_zero hc h0
      obtain ⟨u,rfl⟩ := (hρ R).mp hr
      obtain ⟨v,rfl⟩ := (hρ S).mp hs
      have e : (π*u)^3 + A*(π*v)^3 = π^3*(u^3 + A*v^3) := by ring
      rw [e] at h hz
      rw [multiplicity_mul hp (finite_mult hn hz),
        multiplicity_pow_self hp.ne_zero hp.not_isUnit] at h
      have lt : multiplicity π (u^3 + A*v^3) < n := by omega
      rw [← h]
      exact Nat.dvd_add dvd_rfl (ih _ lt u v rfl)
    rw [← h, multiplicity_eq_zero_of_not_dvd hd]
    exact dvd_zero _

/-- Away from the complementary factor, the binary cubic identity forces a triple order. -/
theorem cubic_multiplicity (hn : π.norm = p) (ρ : E →+* ZMod p)
    (hρ : ∀ z, ρ z = 0 ↔ π ∣ z) (hc : ¬∃ c : ZMod p, c^3 = ρ A)
    (hH : ρ H ≠ 0) (he : F*H = R^3 + A*S^3) : 3 ∣ multiplicity π F := by
  by_cases hF : F = 0
  · rw [hF, multiplicity_zero_right]
    exact dvd_zero _
  have h := cubic_order hn ρ hρ hc R S
  have hH' : H ≠ 0 := by intro e; simp [e] at hH
  rw [← he, multiplicity_mul (primeNorm hn) (finite_mult hn (mul_ne_zero hF hH')),
    multiplicity_eq_zero_of_not_dvd (mt (hρ H).mpr hH), add_zero] at h
  exact h

end Eisen
end OddOrderTranscendentalBrauerAndEnriquesTowers
end
