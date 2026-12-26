import AlgebraicLifting.Macaulay.Blocks
import AlgebraicLifting.Macaulay.Orient

/-! Cancellation of matching corrections over the universal coefficient ring. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Macaulay

open MvPolynomial Matrix Finset

variable {n : ℕ} {d : Fin n → ℕ} {R : Type*} [CommRing R] {o : Order n} {b : Bool}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 500000

theorem extra_pair (d : Fin n → ℕ) (o : Order n) (f : Fin n → Form n R) :
    (correction d o false f).det = (correction d o true f).det := by
  rw [← det_submatrix_equiv_self (extraEquiv d o)]
  apply triangular_det (fun p => reverseLast o (row p.val))
  · exact fun _ q h => rev_le (last_mono (show marks q.val ≠ ∅ from q.property) h)
  · intro p q h
    have ht : tiled d o true f (extraEquiv d o p).val (extraEquiv d o q).val ≠ 0 := h
    have he := last_mono (odd_nonempty _) ht
    exact rev_le (s := row p.val) (t := row q.val) (o := o) he
  intro p q he
  change (if marks p.val = marks q.val then matrixFor d o f (row p.val) (row q.val) else 0) =
    (if toggle (lastHit o (row p.val)) (marks p.val) =
      toggle (lastHit o (row q.val)) (marks q.val) then
      matrixFor d o f (row p.val) (row q.val) else 0)
  rw [rev_eq he]
  have hi : Function.Injective (toggle (lastHit o (row q.val))) :=
    Function.Involutive.injective (toggle_twice _)
  simp only [hi.eq_iff]

theorem map_tiled {S : Type*} [CommRing S] (φ : R →+* S) (d : Fin n → ℕ)
    (o : Order n) (b : Bool) (f : Fin n → Form n R) :
    (tiled d o b f).map φ = tiled d o b (fun i => MvPolynomial.map φ (f i)) := by
  ext p q
  simp only [tiled,Matrix.map_apply,of_apply,apply_ite φ,map_zero,← map_matrix]

theorem tiled_ne (d : Fin n → ℕ) (o : Order n) (b : Bool) :
    (tiled d o b (genericForm d)).det ≠ 0 := by
  intro he
  have h := congrArg (specialize d (powers d : Fin n → Form n ℤ)) he
  rw [RingHom.map_det,RingHom.mapMatrix_apply,map_tiled,specialize_forms (powers_hom d),
    tiled_powers,det_one,map_zero] at h
  exact one_ne_zero h

theorem auxiliary_ne (d : Fin n → ℕ) (o : Order n) :
    (correction d o false (genericForm d)).det ≠ 0 := by
  have h := tiled_ne d o false
  rw [even_tiles] at h
  exact right_ne_zero_of_mul h

theorem cross_formula (d : Fin n → ℕ) (o t : Order n) :
    (matrixFor d o (genericForm d)).det * (minorFor d t (genericForm d)).det =
      (minorFor d o (genericForm d)).det * (matrixFor d t (genericForm d)).det := by
  have h := tiled_cross (generic_hom d) o t
  simp only [even_tiles,odd_tiles,← extra_pair] at h
  conv_lhs at h => rw [mul_mul_mul_comm]
  conv_rhs at h => rw [mul_mul_mul_comm]
  exact mul_right_cancel₀ (mul_ne_zero (auxiliary_ne d o) (auxiliary_ne d t)) h

end AlgebraicLifting.Macaulay
