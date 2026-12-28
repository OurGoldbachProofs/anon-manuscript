import NoetherCalogeroMoserAndBrauerObstructions.NcmFCongruence

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

noncomputable section

open Matrix

variable (k : Type*) [Field k] (n : ℕ)
variable (A : Matrix (Fin n) (Fin n) (ratField k n))
variable (he : ∀ (σ : Equiv.Perm (Fin n)) i j, permAction k n σ (A i j) = A (σ i) (σ j))

/-- Congruence by the power basis places the bilinear form over the symmetric field. -/
def descendedForm : Matrix (Fin n) (Fin n) (symField k n) :=
  Matrix.of fun i j => ⟨_, covariantPair_mem_sym k n A he i j⟩

theorem descendedForm_det :
    ((descendedForm k n A he).det : ratField k n) =
      (vandermonde (rootVar k n)).det ^ 2 * A.det := by
  change (symField k n).val _ = _
  rw [AlgHom.map_det]
  exact congruence_det (vandermonde (rootVar k n)) A

theorem descendedForm_isSquare (h₂ : (2 : k) ≠ 0) (r : symField k n)
    (hA : ∀ i j, A i j + A j i = 2 * (r : ratField k n) * (r : ratField k n)) :
    IsSquare (descendedForm k n A he).det := by
  have h₂' : (2 : symField k n) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero_iff (algebraMap k (symField k n))
      (algebraMap k (symField k n)).injective).mpr h₂
  let v : Fin n → symField k n := fun i => r * ⟨_, columnSum_mem_sym k n i⟩
  apply det_rankOne_symmetrization_isSquare h₂' n _ v
  intro i j
  apply Subtype.ext
  exact congruence_pair (vandermonde (rootVar k n)) A (r : ratField k n) hA i j

include he in
theorem descendedForm_root (h₂ : (2 : k) ≠ 0) (r : symField k n)
    (hA : ∀ i j, A i j + A j i = 2 * (r : ratField k n) * (r : ratField k n)) :
    ∃ q : symField k n, (q : ratField k n) ^ 2 =
      (vandermonde (rootVar k n)).det ^ 2 * A.det := by
  obtain ⟨q,hq⟩ := descendedForm_isSquare k n A he h₂ r hA
  refine ⟨q, ?_⟩
  rw [← descendedForm_det k n A he, hq, sq]
  rfl

end

end NoetherCalogeroMoserAndBrauerObstructions
