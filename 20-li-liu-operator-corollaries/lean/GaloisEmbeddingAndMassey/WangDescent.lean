import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GaloisEmbeddingAndMassey.Wang

variable {K E : Type*} [Field K] [Field E] [Algebra K E]
variable {m : ℕ} {a : K}

/-- Frobenius fixed-root condition on a finite normal splitting field. -/
def RootCover (K E : Type*) [Field K] [Field E] [Algebra K E] (m : ℕ) (a : K) : Prop :=
  ∀ σ : E ≃ₐ[K] E, ∃ x : E, x ^ m = algebraMap K E a ∧ σ x = x

def Inverts (c : E ≃ₐ[K] E) (m : ℕ) : Prop :=
  ∀ z : E, z ^ m = 1 → c z = z⁻¹

theorem complex_inverts (F : IntermediateField ℚ ℂ) [Normal ℚ F] (hm : m ≠ 0) :
    ∃ c : F ≃ₐ[ℚ] F, Inverts c m := by
  let τ := Complex.conjAe.restrictScalars ℚ
  refine ⟨τ.restrictNormal F, ?_⟩
  intro z hz
  have h : (algebraMap F ℂ z) ^ m = 1 := by rw [← map_pow, hz, map_one]
  apply (algebraMap F ℂ).injective
  rw [AlgEquiv.restrictNormal_commutes, map_inv₀]
  exact (Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one h hm)).symm

theorem descends [FiniteDimensional K E] [IsGalois K E] {x : E}
    (h : ∀ σ : E ≃ₐ[K] E, σ x = x) : ∃ y : K, algebraMap K E y = x := by
  apply IntermediateField.mem_bot.mp
  rw [← IsGalois.fixedField_top, IntermediateField.mem_fixedField_iff]
  exact fun σ _ => h σ

theorem root_ratio (ha : a ≠ 0) {x y : E}
    (hx : x ^ m = algebraMap K E a) (hy : y ^ m = algebraMap K E a) :
    (x / y) ^ m = 1 := by
  rw [div_pow, hx, hy, div_self (map_ne_zero_iff _ (algebraMap K E).injective |>.mpr ha)]

theorem nonzero_root (hm : m ≠ 0) (ha : a ≠ 0) {x : E}
    (hx : x ^ m = algebraMap K E a) : x ≠ 0 := by
  intro h
  rw [h, zero_pow hm, eq_comm] at hx
  exact ha ((algebraMap K E).injective (by rw [hx, map_zero]))

/-- The commutator fixes some root by the cover and centralizes all
roots of unity, hence fixes every root. -/
theorem commute_on_roots (hm : m ≠ 0) (ha : a ≠ 0) (h : RootCover K E m a)
    {c : E ≃ₐ[K] E} (hc : Inverts c m) (σ : E ≃ₐ[K] E)
    {x : E} (hx : x ^ m = algebraMap K E a) : c (σ x) = σ (c x) := by
  obtain ⟨y, hy, he⟩ := h ((σ.trans c).trans (c.trans σ).symm)
  have he' : c (σ y) = σ (c y) := (c.trans σ).symm_apply_eq.mp he
  have hz := root_ratio ha hx hy
  have heq : c (σ (x / y)) = σ (c (x / y)) := by
    rw [hc _ (by rw [← map_pow, hz, map_one]), hc _ hz, map_inv₀]
  calc
    c (σ x) = c (σ (x / y * y)) := by rw [div_mul_cancel₀ _ (nonzero_root hm ha hy)]
    _ = σ (c (x / y * y)) := by rw [map_mul, map_mul, heq, he', map_mul c, map_mul σ]
    _ = σ (c x) := by rw [div_mul_cancel₀ _ (nonzero_root hm ha hy)]

theorem fixed_or_negative (hm : m ≠ 0) (ha : a ≠ 0) (h : RootCover K E m a)
    {c : E ≃ₐ[K] E} (hc : Inverts c m) {x : E} (hx : x ^ m = algebraMap K E a)
    (hcfix : c x = x) (σ : E ≃ₐ[K] E) : σ x = x ∨ σ x = -x := by
  have hs : σ x ^ m = algebraMap K E a := by rw [← map_pow, hx, AlgEquiv.commutes]
  have hr := hc _ (root_ratio ha hs hx)
  rw [map_div₀, commute_on_roots hm ha h hc σ hx, hcfix, inv_div] at hr
  have he := (div_eq_div_iff (nonzero_root hm ha hx) (nonzero_root hm ha hs)).mp hr
  exact sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa [sq] using he)

/-- A negative sign forces two simultaneous, incompatible actions
on fourth roots in the non-special case. -/
theorem two_actions (ha : a ≠ 0) (h : RootCover K E m a)
    {c : E ≃ₐ[K] E} (hc : Inverts c m) {x : E} (hx : x ^ m = algebraMap K E a)
    (hcfix : c x = x) {σ : E ≃ₐ[K] E} (hs : σ x = -x) :
    ∃ u v : E, u ^ m = 1 ∧ v ^ m = 1 ∧ σ u = -u ∧ σ v = -v⁻¹ := by
  obtain ⟨y, hy, he⟩ := h σ
  obtain ⟨z, hz, hf⟩ := h (σ.trans c)
  have hv := root_ratio ha hz hx
  refine ⟨y / x, z / x, root_ratio ha hy hx, hv, ?_, ?_⟩
  · rw [map_div₀, he, hs, div_neg]
  · apply c.injective
    rw [map_neg, map_inv₀, hc _ hv, inv_inv, map_div₀, map_div₀, hs, map_neg, hcfix]
    change c (σ z) = z at hf
    rw [hf, div_neg]

theorem fourth_contradiction [CharZero E] (σ : E ≃ₐ[K] E) {u v : E}
    (hu : u ^ 4 = 1) (hv : v ^ 4 = 1) (hs : σ u = -u) (ht : σ v = -v⁻¹) : False := by
  have hneg : ∀ z : E, z ^ 2 = 1 → σ z = -z → False := by
    intro z h hz
    rcases sq_eq_one_iff.mp h with h' | h' <;> rw [h'] at hz <;> norm_num at hz
  have hu' : u ^ 2 = -1 := by
    rw [show 4 = 2 * 2 by rfl, pow_mul, sq_eq_one_iff] at hu
    exact hu.resolve_left fun e => hneg _ e hs
  have hv' : v ^ 2 = -1 := by
    rw [show 4 = 2 * 2 by rfl, pow_mul, sq_eq_one_iff] at hv
    apply hv.resolve_left
    intro e
    apply hneg v e
    rcases sq_eq_one_iff.mp e with h' | h' <;> rw [ht, h'] <;> norm_num
  have hne : v ≠ 0 := by intro h; rw [h] at hv'; norm_num at hv'
  have he : σ v = v := by
    apply mul_left_cancel₀ hne
    rw [ht, mul_neg, mul_inv_cancel₀ hne, ← sq, hv']
  have he' : σ u = u := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hu'.trans hv'.symm) with h | h <;>
      rw [h] <;> simp [he]
  have hz : u = 0 := by
    have h2 : 2 * u = 0 := by rw [two_mul, add_eq_zero_iff_eq_neg]; exact he'.symm.trans hs
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  rw [hz] at hu'
  norm_num at hu'

theorem odd_multiple_of_four (h : ¬8 ∣ m) : ∃ t : ℕ, Odd t ∧ m ∣ t * 4 := by
  by_cases h4 : 4 ∣ m
  · obtain ⟨t, rfl⟩ := h4
    exact ⟨t, by rw [Nat.odd_iff]; omega, by rw [mul_comm]⟩
  by_cases h2 : 2 ∣ m
  · obtain ⟨t, rfl⟩ := h2
    exact ⟨t, by rw [Nat.odd_iff]; omega, 2, by ring⟩
  exact ⟨m, by rw [Nat.odd_iff]; omega, 4, rfl⟩

theorem nonspecial [CharZero E] [FiniteDimensional K E] [IsGalois K E]
    (h8 : ¬8 ∣ m) (ha : a ≠ 0) (h : RootCover K E m a)
    {c : E ≃ₐ[K] E} (hc : Inverts c m) : ∃ x : K, x ^ m = a := by
  obtain ⟨x, hx, hcfix⟩ := h c
  obtain ⟨t, ht, hd⟩ := odd_multiple_of_four h8
  obtain ⟨q, hq⟩ := hd
  have hm : m ≠ 0 := by omega
  have hfix : ∀ σ : E ≃ₐ[K] E, σ x = x := by
    intro σ
    apply (fixed_or_negative hm ha h hc hx hcfix σ).resolve_right
    intro hs
    obtain ⟨u, v, hu, hv, hu', hv'⟩ := two_actions ha h hc hx hcfix hs
    apply fourth_contradiction σ (u := u ^ t) (v := v ^ t)
    · rw [← pow_mul, hq, pow_mul, hu, one_pow]
    · rw [← pow_mul, hq, pow_mul, hv, one_pow]
    · rw [map_pow, hu', ht.neg_pow]
    · rw [map_pow, hv', ht.neg_pow, inv_pow]
  obtain ⟨y, hy⟩ := descends hfix
  exact ⟨y, (algebraMap K E).injective (by rw [map_pow, hy, hx])⟩

/-- The finite exceptional set is a set of rational primes.
The archimedean condition can only narrow this test. -/
def LocalPowers (S : Finset ℕ) (m : ℕ) (a : ℚ) : Prop :=
  ∀ p : ℕ, ∀ [Fact p.Prime], p ∉ S → ∃ x : ℚ_[p], x ^ m = a

/-- Chebotarev input on the compositum of the splitting field with
the quadratic field generated by a square root of two. -/
def FrobeniusRootTest : Prop :=
  ∀ (S : Finset ℕ) (m : ℕ) (a : ℚ), m ≠ 0 → a ≠ 0 → LocalPowers S m a →
    ∃ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F ∧ IsGalois ℚ F ∧
      (∃ t : F, t ^ 2 = 2) ∧ RootCover ℚ F m a

theorem nonspecial_rational (hf : FrobeniusRootTest) {S : Finset ℕ}
    (h8 : ¬8 ∣ m) {r : ℚ} (hr : r ≠ 0) (h : LocalPowers S m r) :
    ∃ x : ℚ, x ^ m = r := by
  have hm : m ≠ 0 := by omega
  obtain ⟨F, hfin, hgal, _, hcov⟩ := hf S m r hm hr h
  obtain ⟨c, hc⟩ := complex_inverts F hm
  exact nonspecial h8 hr hcov hc

end GaloisEmbeddingAndMassey.Wang

