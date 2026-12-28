import NoetherCalogeroMoserAndBrauerObstructions.NcmCOrthogonality

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions.Cyclic

open IntermediateField

variable {n : ℕ} {k E : Type*} [Field k] [Field E] [Algebra k E]
variable {z u : E} {σ : E ≃ₐ[k] E} {K : IntermediateField k E}

theorem iterateEigenvector (hf : σ z = z) (hu : σ u = z * u) (i : ℕ) :
    (σ ^ i) u = z ^ i * u := by
  induction i with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, hf, hu,
        ← mul_assoc, pow_succ]

theorem orbitMonomial (hz : IsPrimitiveRoot z n) (hf : σ z = z) (hu : σ u = z * u)
    (hm : u ^ n ∈ K) (hK : ∀ x ∈ K, σ x = x) (a : K) (d : ℕ) :
    (∑ i ∈ Finset.range n, (σ ^ i) ((a : E) * u ^ d)) ∈ K := by
  classical
  have hfix (i : ℕ) : (σ ^ i) (a : E) = (a : E) := by
    induction i with
    | zero => simp
    | succ i hi => rw [pow_succ', AlgEquiv.mul_apply, hi, hK _ a.property]
  have hp : (z ^ d) ^ n = 1 := by rw [pow_right_comm, hz.pow_eq_one, one_pow]
  have hi (i : ℕ) : (σ ^ i) ((a : E) * u ^ d) = (z ^ d) ^ i * ((a : E) * u ^ d) := by
    rw [map_mul, hfix, map_pow, iterateEigenvector hf hu, mul_pow, pow_right_comm z i d,
        mul_left_comm]
  simp only [hi, ← Finset.sum_mul, powerSum _ hp]
  split
  · next h =>
    obtain ⟨t, rfl⟩ := (hz.pow_eq_one_iff_dvd d).mp h
    rw [pow_mul]
    exact K.mul_mem (K.natCast_mem _) (K.mul_mem a.property (pow_mem hm t))
  · rw [zero_mul]; exact K.zero_mem

end NoetherCalogeroMoserAndBrauerObstructions.Cyclic
