import AlgebraicLifting.Convex.DiscPolarization
import Mathlib.Algebra.MvPolynomial.Basic

/-! # The squarefree coefficient of the determinant

The full multivariate expansion selects an argument independently in each
row. A term contains every variable exactly once precisely when this
selection is a permutation. Thus the squarefree coefficient is n! times
the normalized mixed discriminant.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section

namespace AlgebraicLifting.Convex

open Matrix Finset MvPolynomial

variable {n : ℕ} {F : Type*} [Field F]
local notation "Mat" => Matrix (Fin n) (Fin n) F
local notation "Pol" => MvPolynomial (Fin n) F

theorem det_variable_sum (A : Fin n → Mat) :
    (∑ k, (X k : Pol) • (A k).map (C : F →+* Pol)).det =
      ∑ f : Fin n → Fin n, monomial (∑ i, Finsupp.single (f i) 1)
        (det (Matrix.of fun i j => A (f i) i j)) := by
  let h := fun i k j : Fin n => (X k : Pol) * C (A k i j)
  have he : (∑ k, (X k : Pol) • (A k).map (C : F →+* Pol)) =
      Matrix.of fun i => ∑ k, h i k := by
    apply Matrix.ext
    intro i j
    rw [Matrix.sum_apply, of_apply, Finset.sum_apply]
    rfl
  rw [he]
  change (detRowAlternating.toMultilinearMap (fun i => ∑ k, h i k)) = _
  rw [MultilinearMap.map_sum _ h]
  refine sum_congr rfl fun f _ => ?_
  let B : Mat := Matrix.of fun i j => A (f i) i j
  let φ : F →+* Pol := C
  have hp : (∏ i, (X (f i) : Pol)) = monomial (∑ i, Finsupp.single (f i) 1) 1 :=
    (monomial_sum_one _ _).symm
  exact (det_mul_column (fun i => X (f i)) (φ.mapMatrix B)).trans (by
    rw [← φ.map_det, hp, mul_comm]
    change C B.det * _ = _
    rw [C_mul_monomial, mul_one])

theorem exponent_squarefree_iff (f : Fin n → Fin n) :
    (∑ i, Finsupp.single (f i) (1 : ℕ)) = ∑ i, Finsupp.single i 1 ↔ Function.Bijective f := by
  constructor
  · intro h
    apply (Fintype.bijective_iff_surjective_and_card f).mpr
    refine ⟨fun j => ?_, rfl⟩
    by_contra! he
    have hu := DFunLike.congr_fun h j
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply, he] at hu
  · intro h
    exact Equiv.sum_comp (Equiv.ofBijective f h) (fun i => Finsupp.single i 1)

theorem mixedDisc_coefficient [CharZero F] (A : Fin n → Mat) :
    (∑ k, (X k : Pol) • (A k).map (C : F →+* Pol)).det.coeff (∑ i, Finsupp.single i 1) =
      (n.factorial : F) * mixedDisc A := by
  classical
  rw [det_variable_sum, coeff_sum, mixedDisc_eq, mul_inv_cancel_left₀
    (by exact_mod_cast n.factorial_ne_zero)]
  simp_rw [coeff_monomial, exponent_squarefree_iff]
  rw [← sum_filter]
  refine sum_bij (fun f hf => Equiv.ofBijective f (mem_filter.mp hf).2)
    (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro f _ g _ h
    exact funext fun i => DFunLike.congr_fun h i
  · intro σ _
    exact ⟨σ, mem_filter.mpr ⟨mem_univ _, σ.bijective⟩, Equiv.ext fun _ => rfl⟩

end AlgebraicLifting.Convex
