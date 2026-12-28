import NoetherCalogeroMoserAndBrauerObstructions.NcmFWreath
import NoetherCalogeroMoserAndBrauerObstructions.NcmFReflectionBasis
import NoetherCalogeroMoserAndBrauerObstructions.NcmFPowerRealization

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions.Monomial

noncomputable section

open IntermediateField Equiv.Perm Matrix

variable (k : Type*) [Field k] (m n : ℕ) [NeZero m]

/-- The determinant of the matrix implementing the coordinate substitution. -/
theorem monomial_det (π : Equiv.Perm (Fin n)) (c : Fin n → k) :
    (diagonal c * (1 : Matrix (Fin n) (Fin n) k).submatrix π id).det =
      (∏ i, c i) * coeffSign k (sign π) := by
  rw [det_mul, det_diagonal, det_permute, det_one, mul_one]
  rfl

def detOneField (p : ℕ) :=
  monomialField k m n (fun π c =>
    (∏ i, c i) ^ (m/p) = 1 ∧ (∏ i, c i) * coeffSign k (sign π) = 1)

def mixedRoot := Signed.productRoot k n * powerMap k m n (orientedProduct k n)

theorem mixedRoot_nonzero : mixedRoot k m n ≠ 0 :=
  mul_ne_zero (Signed.productRoot_ne k n) ((map_ne_zero_iff (powerMap k m n)
    (powerMap k m n).injective).mpr (orientedProduct_nonzero k n))

theorem mixedRoot_action {σ : ratField k n ≃ₐ[k] ratField k n} {π : Equiv.Perm (Fin n)}
    {c : Fin n → k} (h : acts k m n σ π c) :
    σ (mixedRoot k m n) =
      algebraMap k _ ((∏ i, c i) * coeffSign k (sign π)) * mixedRoot k m n := by
  rw [mixedRoot, map_mul, monomial_product k m n h, powerEquivariance k m n h,
    permAction_orientedProduct, map_mul, map_mul (algebraMap _ _), mul_mul_mul_comm]
  rcases Int.units_eq_one_or (sign π) with e | e <;>
    simp [e, coeffSign_negative, mul_comm, mul_left_comm]

theorem mixedRoot_fixed {σ : ratField k n ≃ₐ[k] ratField k n} {π : Equiv.Perm (Fin n)}
    {c : Fin n → k} (h : acts k m n σ π c) :
    σ (mixedRoot k m n) = mixedRoot k m n ↔ (∏ i, c i) * coeffSign k (sign π) = 1 := by
  rw [mixedRoot_action k m n h]
  constructor
  · intro e
    apply (algebraMap k (ratField k n)).injective
    apply mul_right_cancel₀ (mixedRoot_nonzero k m n)
    rw [map_one, one_mul, e]
  · intro e
    rw [e, map_one, one_mul]

theorem sign_factor (a : k) (u : ℤˣ) (h : a * coeffSign k u = 1) :
    a = coeffSign k u := by
  have he := congrArg (· * coeffSign k u) h
  rw [mul_assoc, ← map_mul, Int.units_mul_self, map_one, mul_one, one_mul] at he
  exact he

theorem detOne_even {ζ : k} (hz : IsPrimitiveRoot ζ m) (p : ℕ) (he : Even (m/p)) :
    detOneField k m n p = powerBase k m n ⊔ adjoin k {mixedRoot k m n} := by
  apply fixed_monomial k m n hz _ _ le_sup_left
  intro σ π c h
  rw [fixingSubgroup_sup, Subgroup.mem_inf, Signed.fixingGenerated]
  simp only [acts_base k m n h, Set.mem_singleton_iff, forall_eq, true_and,
    mixedRoot_fixed k m n h]
  refine ⟨fun h' => ⟨?_,h'⟩, And.right⟩
  rw [sign_factor k _ _ h']
  rcases Int.units_eq_one_or (sign π) with hπ | hπ
  · rw [hπ, map_one, one_pow]
  · rw [hπ, coeffSign_negative, he.neg_one_pow]

end

end NoetherCalogeroMoserAndBrauerObstructions.Monomial
