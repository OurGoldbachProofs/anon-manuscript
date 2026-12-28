import NoetherCalogeroMoserAndBrauerObstructions.NcmOrientationSeries

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

noncomputable section
open Matrix Equiv.Perm
variable (k : Type*) [Field k] (n : ℕ)

theorem normalized_square (p : ratField k n)
    (h : p^2 + p = orientationSeries (rootVar k n)) :
    (1+2*p)^2 = orientDet (spectral (rootVar k n)) := by
  rw [orientation_expansion, ← h]
  ring

theorem normalized_separation (p : ratField k n)
    (h : p^2 + p = orientationSeries (rootVar k n)) : -1-p ≠ p := by
  intro e
  apply orientation_nonzero k n
  rw [← normalized_square k n p h, show 1+2*p = 0 from by
    calc
      _ = p - (-1-p) := by ring
      _ = 0 := by rw [e,sub_self], zero_pow (by decide : 2 ≠ 0)]

/-- Fieldwise existence and the two transformation laws of Proposition 4.
In the binary case the chosen solution has the upper-pair normalization. -/
theorem normalized_orientation (hn : 2 ≤ n) :
    ∃ p : ratField k n, p^2 + p = orientationSeries (rootVar k n) ∧
      p ∈ altField k n ∧
      (∀ σ : Equiv.Perm (Fin n), sign σ = -1 → permAction k n σ p = -1-p) ∧
      ((2 : k) = 0 → p = berlekampRoot k n) := by
  by_cases h₂ : (2 : k) = 0
  · let : CharP k 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa using h₂)
    let := ratField_char_two k n
    refine ⟨berlekampRoot k n,?_,berlekampRoot_mem_alt k n,?_,fun _ => rfl⟩
    · have hz : (2 : ratField k n) = 0 := by
        simpa only [map_ofNat, map_zero] using congrArg (algebraMap k (ratField k n)) h₂
      rw [orientation_binary _ hz hn, berlekamp_spectral_equation k n hn]
    · intro σ hs
      rw [permAction_berlekampRoot, hs, parityBit_negative, sub_eq_add_neg,
        CharTwo.neg_eq, CharTwo.neg_eq, add_comm]
  have hz : (2 : ratField k n) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero_iff (algebraMap k (ratField k n))
      (algebraMap k (ratField k n)).injective).mpr h₂
  obtain ⟨a,ha,hs⟩ := spectral_orientation_root k n h₂
  refine ⟨(a-1)/2,?_,?_,?_,fun h => (h₂ h).elim⟩
  · change a^2 = orientDet _ at ha
    rw [orientation_expansion] at ha
    apply mul_left_cancel₀ (show (2 : ratField k n)^2 ≠ 0 from pow_ne_zero _ hz)
    calc
      _ = a^2-1 := by field_simp; ring
      _ = _ := by rw [ha]; ring
  · apply (mem_altField k n _).mpr
    intro σ hσ
    rw [map_div₀, map_sub, map_one, map_ofNat, hs, hσ, map_one, one_mul]
  · intro σ hσ
    rw [map_div₀, map_sub, map_one, map_ofNat, hs, hσ, coeffSign_negative]
    field_simp
    ring

end

end NoetherCalogeroMoserAndBrauerObstructions
