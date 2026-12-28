import NoetherCalogeroMoserAndBrauerObstructions.NcmFDescent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

noncomputable section

open Matrix Equiv.Perm

variable (k : Type*) [Field k] (n : ℕ)

theorem ratio_vandermonde_transforms (q : symField k n) (σ : Equiv.Perm (Fin n)) :
    permAction k n σ ((q : ratField k n) / (vandermonde (rootVar k n)).det) =
      coeffSign (ratField k n) (sign σ) *
        ((q : ratField k n) / (vandermonde (rootVar k n)).det) := by
  rw [map_div₀, (mem_symField k n _).mp q.property σ, vandermonde_sign]
  rcases Int.units_eq_one_or (sign σ) with h | h
  · rw [h, map_one, one_mul, one_mul]
  · rw [h, coeffSign_negative, neg_one_mul, div_neg, neg_one_mul]

/-- A covariant form with a constant symmetric part has a determinant
whose square root changes by the sign character. -/
theorem covariant_determinant_root (A : Matrix (Fin n) (Fin n) (ratField k n))
    (he : ∀ (σ : Equiv.Perm (Fin n)) i j, permAction k n σ (A i j) = A (σ i) (σ j))
    (h₂ : (2 : k) ≠ 0) (r : symField k n)
    (hA : ∀ i j, A i j + A j i = 2 * (r : ratField k n) * (r : ratField k n)) :
    ∃ p : ratField k n, p ^ 2 = A.det ∧
      ∀ σ, permAction k n σ p = coeffSign (ratField k n) (sign σ) * p := by
  obtain ⟨q,hq⟩ := descendedForm_root k n A he h₂ r hA
  refine ⟨(q : ratField k n) / (vandermonde (rootVar k n)).det, ?_,
    ratio_vandermonde_transforms k n q⟩
  have hW := det_vandermonde_ne_zero_iff.mpr (rootVar_injective k n)
  rw [div_pow, hq, mul_div_cancel_left₀ _ (pow_ne_zero 2 hW)]

theorem signGenerator_mem (p : ratField k n)
    (h : ∀ σ, permAction k n σ p = coeffSign (ratField k n) (sign σ) * p) :
    p ∈ altField k n := by
  apply (mem_altField k n _).mpr
  intro σ hσ
  rw [h, hσ, map_one, one_mul]

theorem signGenerator_odd_ne (p : ratField k n) (hp : p ≠ 0)
    (h : ∀ σ, permAction k n σ p = coeffSign (ratField k n) (sign σ) * p)
    (h₂ : (2 : k) ≠ 0) (τ : Equiv.Perm (Fin n)) (hτ : sign τ = -1) :
    permAction k n τ p ≠ p := by
  have h₂' : (2 : ratField k n) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero_iff (algebraMap k (ratField k n))
      (algebraMap k (ratField k n)).injective).mpr h₂
  rw [h, hτ, coeffSign_negative, neg_one_mul]
  intro he
  exact (mul_ne_zero h₂' hp) (by
    rw [two_mul]
    exact (congrArg (· + p) he.symm).trans (neg_add_cancel _))

end

end NoetherCalogeroMoserAndBrauerObstructions
