import SerreUniformitySiegelAndNonSplitCartan.SusParameters

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan

theorem ofInverseProduct {K : Type} [Field K] {a b : K} (ha : a ≠ 0)
    (h : b * a = 1 ∨ b * a = -1) : b = a⁻¹ ∨ b = -(a⁻¹) := by
  have h' : b = b * a * a⁻¹ := (mul_inv_cancel_right₀ ha b).symm
  rcases h with h | h
  · left
    simpa only [h, one_mul] using h'
  · right
    simpa only [h, neg_one_mul] using h'

theorem transportSign {K : Type} [Field K] {a b : K} (ha : a ≠ 0)
    (h : FactorTransport a b) : SignedEquivalent a b := by
  obtain ⟨s,t,hs,ht,h|h⟩ := h
  · have he := h 1
    unfold SignedEquivalent
    rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;>
      simp only [one_mul, mul_one, neg_one_mul, mul_neg, neg_inj] at he <;> grind
  · have he := h 1
    right
    right
    apply ofInverseProduct ha
    rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;>
      simp only [one_mul, mul_one, neg_one_mul, mul_neg, neg_inj] at he <;> grind

theorem signedTransport {K : Type} [Field K] {a b : K} (ha : a ≠ 0)
    (h : SignedEquivalent a b) : FactorTransport a b := by
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨1, 1, .inl rfl, .inl rfl, .inl fun x => by simp⟩
  · exact ⟨1, -1, .inl rfl, .inr rfl, .inl fun x => by simp⟩
  · exact ⟨1, 1, .inl rfl, .inl rfl, .inr fun x => by simp [ha]⟩
  · exact ⟨1, -1, .inl rfl, .inr rfl, .inr fun x => by simp [ha]⟩

theorem factorClassification {p : Nat.Primes} (a b : Genuine p) :
    FactorTransport (parameter a) (parameter b) ↔ SignedEquivalent (parameter a) (parameter b) :=
  ⟨transportSign a.val.val.ne_zero, signedTransport a.val.val.ne_zero⟩

end SerreUniformitySiegelAndNonSplitCartan
