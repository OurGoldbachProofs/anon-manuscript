import NoetherCalogeroMoserAndBrauerObstructions.NcmCOrbit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions.Cyclic

open IntermediateField Polynomial

variable {n : ℕ} [NeZero n] {k E : Type*} [Field k] [Field E] [Algebra k E]
variable {z u : E} {σ : E ≃ₐ[k] E} {K : IntermediateField k E}

omit [NeZero n] in
theorem orbitPolynomial (hz : IsPrimitiveRoot z n) (hf : σ z = z) (hu : σ u = z * u)
    (hm : u ^ n ∈ K) (hK : ∀ x ∈ K, σ x = x) (f : K[X]) :
    (∑ i ∈ Finset.range n, (σ ^ i) (aeval u f)) ∈ K := by
  rw [f.as_sum_range_C_mul_X_pow]
  simp only [map_sum, map_mul, map_pow, aeval_C, aeval_X]
  rw [Finset.sum_comm]
  apply K.sum_mem
  intro d _
  change (∑ i ∈ Finset.range n, (σ ^ i) (f.coeff d : E) * ((σ ^ i) u) ^ d) ∈ K
  simpa only [map_mul, map_pow] using orbitMonomial hz hf hu hm hK (f.coeff d) d

theorem integralPower (hm : u ^ n ∈ K) : IsIntegral K u :=
  IsIntegral.of_pow (NeZero.pos n) (isIntegral_algebraMap (x := (⟨u ^ n, hm⟩ : K)))

theorem invariantProjection (hz : IsPrimitiveRoot z n) (hf : σ z = z) (hu : σ u = z * u)
    (hm : u ^ n ∈ K) (hK : ∀ x ∈ K, σ x = x) (v : E) (hv : v ∈ K⟮u⟯)
    (hfix : σ v = v) : v ∈ K := by
  change v ∈ (K⟮u⟯).toSubalgebra at hv
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic (integralPower hm).isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hv
  obtain ⟨f,hf'⟩ := hv
  have h := orbitPolynomial hz hf hu hm hK f
  have hi (i : ℕ) : (σ ^ i) v = v := by
    induction i with
    | zero => simp
    | succ j hj => rw [pow_succ', AlgEquiv.mul_apply, hj, hfix]
  change aeval u f = v at hf'
  rw [hf'] at h
  simp only [hi, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  simpa only [mul_div_cancel_left₀ _ hz.neZero'.out] using K.div_mem h (K.natCast_mem n)

end NoetherCalogeroMoserAndBrauerObstructions.Cyclic
