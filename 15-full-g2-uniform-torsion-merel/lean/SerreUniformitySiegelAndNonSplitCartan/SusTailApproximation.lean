import SerreUniformitySiegelAndNonSplitCartan.SusPrimeIsolation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan

open Matrix

theorem finiteTail (H : Subgroup IntegralGroup) (P : ℕ) (hp : 5 ≤ P)
    (full : ∀ p : Nat.Primes, P < p.val → FullSpecial (H.map (residual p)))
    (k : Nat.Primes → ℕ) (hk : ∀ p, 1 ≤ k p) (g : IntegralGroup)
    (hg : determinant g = 1) (hs : ∀ q : Nat.Primes, q.val ≤ P → g q = 1)
    (s : Finset Nat.Primes) :
    ∃ x ∈ H, determinant x = 1 ∧ ∀ q ∈ s, reduction q (k q) x = reduction q (k q) g := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs' : ∀ q ∈ s, q.val ≤ P
    · refine ⟨1, H.one_mem, map_one _, ?_⟩
      intro q hq
      rw [map_one]
      change 1 = GeneralLinearGroup.map (PadicInt.toZModPow (k q)) (g q)
      rw [hs q (hs' q hq), map_one]
    have hn : s.Nonempty := by
      by_contra h
      exact hs' fun q hq => (h ⟨q,hq⟩).elim
    obtain ⟨p, hps, hmax⟩ := s.exists_max_image (fun q => q.val) hn
    have hlarge : P < p.val := lt_of_not_ge fun h => hs' fun q hq => (hmax q hq).trans h
    have lt : ∀ q ∈ s.erase p, q.val < p.val := by
      intro q hq
      obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hq
      exact lt_of_le_of_ne (hmax q hmem) (fun e => hne (Subtype.ext e))
    obtain ⟨x, hx, hdx, he⟩ := ih _ (Finset.erase_ssubset hps)
    let w : slice ⊤ := ⟨x⁻¹ * g, Subgroup.mem_top _, by
      change determinant (x⁻¹ * g) = 1
      rw [map_mul, map_inv, hdx, hg, inv_one, one_mul]⟩
    obtain ⟨y, hy, hz⟩ := isolateAtPower H p (by omega) k hk _ lt (full p hlarge)
      (slProjection ⊤ p (PadicInt.toZModPow (k p)) w)
    refine ⟨x * y.val, H.mul_mem hx y.property.1, ?_, ?_⟩
    · rw [map_mul, hdx, one_mul]
      exact y.property.2
    intro q hq
    rw [map_mul]
    by_cases hqp : q = p
    · subst q
      have ht := congrArg SpecialLinearGroup.toGL hz
      rw [projectionGL, projectionGL] at ht
      change reduction p (k p) y.val = reduction p (k p) (x⁻¹ * g) at ht
      rw [ht, map_mul, map_inv, mul_inv_cancel_left]
    · have hm := Finset.mem_erase.mpr ⟨hqp,hq⟩
      rw [hy q hm, mul_one, he q hm]

end SerreUniformitySiegelAndNonSplitCartan
