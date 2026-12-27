import GaloisEmbeddingAndMassey.WangLocal
import GaloisEmbeddingAndMassey.WangDescent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GaloisEmbeddingAndMassey.Wang

variable {K E : Type*} [Field K] [Field E] [CharZero E] [Algebra K E] {a : K}

theorem eighth_flip {t z : E} (ht : t ^ 2 = 2) (hz : z ^ 4 = -1)
    {σ : E ≃ₐ[K] E} (hσ : σ z = -z ∨ σ z = -z⁻¹) : σ t = -t := by
  have hne : z ≠ 0 := by intro h; rw [h] at hz; norm_num at hz
  have hs : (z + z⁻¹) ^ 2 = t ^ 2 := by
    rw [ht]
    field_simp
    linear_combination hz
  have he : σ (z + z⁻¹) = -(z + z⁻¹) := by
    rcases hσ with h | h <;> rw [map_add, map_inv₀, h] <;> simp [add_comm]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with e | e
  · rwa [e] at he
  · rw [e, map_neg] at he
    exact neg_injective he

theorem fixes_sign {t : E} (ht : t ^ 2 = 2) (ha : a ≠ 0) (h : RootCover K E 8 a)
    {c : E ≃ₐ[K] E} (hc : Inverts c 8) {x : E} (hx : x ^ 8 = algebraMap K E a)
    (hcfix : c x = x) {σ : E ≃ₐ[K] E} (hs : σ t = t) : σ x = x := by
  apply (fixed_or_negative (by decide) ha h hc hx hcfix σ).resolve_right
  intro hneg
  obtain ⟨u, v, hu, hv, hu', hv'⟩ := two_actions ha h hc hx hcfix hneg
  have ht' : σ t ≠ -t := by
    intro he
    have he' : 2 * t = 0 := by rw [two_mul, add_eq_zero_iff_eq_neg]; exact hs.symm.trans he
    have hz := (mul_eq_zero.mp he').resolve_left (by norm_num)
    rw [hz] at ht
    norm_num at ht
  rw [show 8 = 4 * 2 by rfl, pow_mul, sq_eq_one_iff] at hu hv
  exact fourth_contradiction σ (hu.resolve_right fun h' => ht' (eighth_flip ht h' (Or.inl hu')))
    (hv.resolve_right fun h' => ht' (eighth_flip ht h' (Or.inr hv'))) hu' hv'

omit [CharZero E] in
theorem quadratic_sign_descent {t x : E} (ht : t ^ 2 = 2)
    (hsign : ∀ σ : E ≃ₐ[K] E, σ x = x ∨ σ x = -x)
    (hfix : ∀ σ : E ≃ₐ[K] E, σ t = t → σ x = x) :
    (∀ σ : E ≃ₐ[K] E, σ x = x) ∨ ∀ σ : E ≃ₐ[K] E, σ (x / t) = x / t := by
  have hs : ∀ σ : E ≃ₐ[K] E, σ t = t ∨ σ t = -t := by
    intro σ
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← map_pow, ht, map_ofNat]
  by_cases h : ∀ σ : E ≃ₐ[K] E, σ x = x
  · exact Or.inl h
  push Not at h
  obtain ⟨τ, hτ⟩ := h
  have htτ := (hs τ).resolve_left (fun he => hτ (hfix τ he))
  have hxτ := (hsign τ).resolve_left hτ
  right
  intro σ
  rw [map_div₀]
  rcases hs σ with he | he
  · rw [hfix σ he, he]
  have hf : (σ.trans τ) t = t := by rw [AlgEquiv.trans_apply, he, map_neg, htτ, neg_neg]
  have hn : σ x = -x := by
    apply τ.injective
    rw [map_neg, hxτ, neg_neg]
    exact hfix (σ.trans τ) hf
  rw [hn, he, neg_div_neg_eq]

/-- The possible classes are precisely bounded by the rational power class
and the class of 16. This upper bound works over either real base field. -/
theorem eighth_classes [FiniteDimensional K E] [IsGalois K E] {t : E}
    (ht : t ^ 2 = 2) (ha : a ≠ 0) (h : RootCover K E 8 a)
    {c : E ≃ₐ[K] E} (hc : Inverts c 8) :
    (∃ y : K, y ^ 8 = a) ∨ (∃ y : K, 16 * y ^ 8 = a) := by
  obtain ⟨x, hx, hcfix⟩ := h c
  rcases quadratic_sign_descent ht (fixed_or_negative (by decide) ha h hc hx hcfix)
      (fun _ hs => fixes_sign ht ha h hc hx hcfix hs) with hfix | hfix
  · obtain ⟨y, hy⟩ := descends hfix
    exact Or.inl ⟨y, (algebraMap K E).injective (by rw [map_pow, hy, hx])⟩
  obtain ⟨y, hy⟩ := descends hfix
  right
  refine ⟨y, (algebraMap K E).injective ?_⟩
  have ht' : t ^ 8 = 16 := by rw [show 8 = 2 * 4 by rfl, pow_mul, ht]; norm_num
  rw [map_mul, map_pow, map_ofNat, hy, div_pow, ht', hx, mul_div_cancel₀ _ (by norm_num)]

theorem special_rational (hf : FrobeniusRootTest) {S : Finset ℕ}
    {r : ℚ} (hr : r ≠ 0) (h : LocalPowers S 8 r) :
    (∃ y : ℚ, y ^ 8 = r) ∨ (∃ y : ℚ, 16 * y ^ 8 = r) := by
  obtain ⟨F, hfin, hgal, ⟨t, ht⟩, hcov⟩ := hf S 8 r (by decide) hr h
  obtain ⟨c, hc⟩ := complex_inverts F (by decide : 8 ≠ 0)
  exact eighth_classes ht hr hcov hc

theorem exact_exception (hf : FrobeniusRootTest) (S : Finset ℕ) {r : ℚ} (hr : r ≠ 0) :
    LocalPowers S 8 r ↔
      (∃ y : ℚ, y ^ 8 = r) ∨ (2 ∈ S ∧ ∃ y : ℚ, 16 * y ^ 8 = r) := by
  constructor
  · intro h
    rcases special_rational hf hr h with e | ⟨y, hy⟩
    · exact Or.inl e
    right
    refine ⟨?_, y, hy⟩
    by_contra hn
    obtain ⟨z, hz⟩ := h 2 hn
    apply dyadic_failure (z / (y : ℚ_[2]))
    have hy' : y ≠ 0 := by intro e; rw [e] at hy; simp [hr.symm] at hy
    rw [div_pow, hz, ← hy, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_pow,
      mul_div_cancel_right₀ _ (pow_ne_zero _ (Rat.cast_ne_zero.mpr hy'))]
  · rintro (⟨y, rfl⟩ | ⟨h2, y, rfl⟩) p hp h
    · exact ⟨y, by rw [Rat.cast_pow]⟩
    obtain ⟨z, hz⟩ := odd_local p (fun he => h (he.symm ▸ h2))
    exact ⟨z * y, by rw [mul_pow, hz, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_pow]⟩

theorem exceptional_generator (S : Finset ℕ) : LocalPowers S 8 16 ↔ 2 ∈ S := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨z, hz⟩ := h 2 hn
    exact dyadic_failure z (by rwa [Rat.cast_ofNat] at hz)
  · intro h p hp hn
    rw [Rat.cast_ofNat]
    exact odd_local p (fun he => hn (he.symm ▸ h))

theorem hasse_all_places (hf : FrobeniusRootTest) {r : ℚ} (hr : r ≠ 0)
    (h : LocalPowers ∅ 8 r) : ∃ y : ℚ, y ^ 8 = r := by
  simpa using (exact_exception hf ∅ hr).mp h

end GaloisEmbeddingAndMassey.Wang

