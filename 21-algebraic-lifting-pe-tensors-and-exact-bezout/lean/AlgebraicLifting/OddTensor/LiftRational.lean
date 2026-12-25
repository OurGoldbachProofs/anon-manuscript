import AlgebraicLifting.OddTensor.LiftOdd
import AlgebraicLifting.OddTensor.LiftCongruence

/-! # Rational image and diagonal tests

The skew direction is differentiated before the congruence is formed.
An active diagonal index forces vanishing on its complementary block.
-/

noncomputable section

namespace AlgebraicLifting.OddTensor.Lift

open Polynomial Matrix

variable {p n : ℕ} [Fact p.Prime]

def rational (M : Square n (ZMod p)[X]) : Square n (RatFunc (ZMod p)) :=
  M.map (algebraMap (ZMod p)[X] (RatFunc (ZMod p)))

theorem rational_two_ne (hp : 3 ≤ p) : (2 : RatFunc (ZMod p)) ≠ 0 := by
  simpa only [map_ofNat] using RatFunc.algebraMap_ne_zero (two_ne hp)

theorem wedge_iff_image (H K : Square n (ZMod p)[X]) :
    WedgeCondition H K ↔ ImageCondition (rational H) (rational (K.map derivative)) := by
  rw [image_iff_columns]
  unfold WedgeCondition
  refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun k =>
    forall_congr' fun l => ?_
  rw [← (RatFunc.algebraMap_injective (ZMod p)).eq_iff]
  simp [wedge, rational, Matrix.col]

theorem skew_direction {K : Square n (ZMod p)[X]} (hK : IsSkew K)
    (U : Square n (RatFunc (ZMod p))) :
    (U * rational (K.map derivative) * Uᵀ)ᵀ = -(U * rational (K.map derivative) * Uᵀ) := by
  have e : (rational (K.map derivative))ᵀ = -rational (K.map derivative) := by
    ext i j
    simp [rational, hK i j]
  rw [transpose_mul, transpose_mul, transpose_transpose, e, Matrix.neg_mul,
    Matrix.mul_neg, Matrix.mul_assoc]

theorem wedge_iff_diagonal (hp : 3 ≤ p) {H K : Square n (ZMod p)[X]} (hK : IsSkew K)
    {U : Square n (RatFunc (ZMod p))} {a : Fin n → RatFunc (ZMod p)}
    (hu : IsUnit U.det) (he : U * rational H * Uᵀ = diagonal a) :
    WedgeCondition H K ↔ ActiveCondition a (U * rational (K.map derivative) * Uᵀ) := by
  rw [wedge_iff_image, image_congruence_iff _ _ U hu, he]
  exact image_diagonal_iff (rational_two_ne hp) _ _ (skew_direction hK U)

theorem alternating_odd_image (hp : 3 ≤ p) (hn : Odd n) (L : Square n (ZMod p)[X]) :
    Universal Alternating L ↔ Stationary (sym L) ∧
      ImageCondition (rational (sym L)) (rational ((skew L).map derivative)) := by
  rw [alternating_odd_iff hp hn, wedge_iff_image]

theorem alternating_odd_diagonal (hp : 3 ≤ p) (hn : Odd n) (L : Square n (ZMod p)[X]) :
    ∃ (U : Square n (RatFunc (ZMod p))) (a : Fin n → RatFunc (ZMod p)),
      IsUnit U.det ∧ U * rational (sym L) * Uᵀ = diagonal a ∧
      (Universal Alternating L ↔ Stationary (sym L) ∧
        ActiveCondition a (U * rational ((skew L).map derivative) * Uᵀ)) := by
  obtain ⟨U, a, hu, he⟩ := diagonalize (rational_two_ne hp) (rational (sym L))
    ((sym_isSymm L).map _)
  exact ⟨U, a, hu, he, (alternating_odd_iff hp hn L).trans
    (and_congr_right fun _ => wedge_iff_diagonal hp (skew_isSkew L) hu he)⟩

end AlgebraicLifting.OddTensor.Lift
