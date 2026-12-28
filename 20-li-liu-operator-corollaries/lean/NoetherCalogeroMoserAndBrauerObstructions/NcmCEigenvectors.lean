import NoetherCalogeroMoserAndBrauerObstructions.NcmCFourier

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions.Cyclic

variable {n : ℕ} [NeZero n] {k E : Type*} [Field k] [Field E] [Algebra k E]
variable {z : E} {x : Fin n → E} {σ : E ≃ₐ[k] E}

/-- The rotation moves labels down, so each character contributes ζʲ. -/
theorem rotateFrequency (hz : IsPrimitiveRoot z n) (hf : σ z = z)
    (hx : ∀ i : Fin n, σ (x i) = x (i - 1)) (j : Fin n) :
    σ (frequency z x j) = z ^ j.val * frequency z x j := by
  simp only [frequency, map_sum, map_mul, map_pow, hf, hx, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight (1 : Fin n)) _ _ fun i => ?_
  change (z ^ i.val) ^ j.val * x (i - 1) =
    z ^ j.val * ((z ^ (i - 1).val) ^ j.val * x (i - 1))
  have hi := periodStep hz (i - 1)
  rw [sub_add_cancel] at hi
  rw [hi, mul_pow, mul_comm _ (z ^ j.val), mul_assoc]

theorem firstFrequency (hz : IsPrimitiveRoot z n) (hf : σ z = z)
    (hx : ∀ i : Fin n, σ (x i) = x (i - 1)) :
    σ (frequency z x 1) = z * frequency z x 1 := by
  have h : z ^ (1 : Fin n).val = z := by
    rw [Fin.val_one', hz.eq_orderOf, pow_mod_orderOf, pow_one]
  rw [rotateFrequency hz hf hx, h]

/-- The coordinate in slot 1 is replaced by its nth power. -/
def parameters (y : Fin n → E) (j : Fin n) : E :=
  if j = 1 then y 1 ^ n else y j / y 1 ^ j.val

theorem rotateParameters (hz : IsPrimitiveRoot z n) (hf : σ z = z)
    (hx : ∀ i : Fin n, σ (x i) = x (i - 1)) (j : Fin n) :
    σ (parameters (frequency z x) j) = parameters (frequency z x) j := by
  unfold parameters
  split
  · rw [map_pow, firstFrequency hz hf hx, mul_pow, hz.pow_eq_one, one_mul]
  · rw [map_div₀, map_pow, firstFrequency hz hf hx, rotateFrequency hz hf hx,
        mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ (hz.ne_zero (NeZero.ne n)))]

end NoetherCalogeroMoserAndBrauerObstructions.Cyclic
