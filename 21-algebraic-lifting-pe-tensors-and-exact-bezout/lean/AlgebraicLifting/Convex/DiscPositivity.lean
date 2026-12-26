import AlgebraicLifting.Convex.DiscCongruence
import AlgebraicLifting.Convex.DiscMinors
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Positivity

/-! # Positivity of mixed discriminants

Make one argument the identity by congruence. Its expansion is the average
of the mixed discriminants of principal submatrices. For semidefinite data
pass to the limit from positive definite perturbations.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section

namespace AlgebraicLifting.Convex

open Matrix Finset

variable {n : ℕ}
local notation "RealMat" => Matrix (Fin n) (Fin n) ℝ

theorem mixedDisc_pos (A : Fin n → RealMat) (ha : ∀ i, (A i).PosDef) :
    0 < mixedDisc A := by
  induction n with
  | zero =>
    have he : A = fun _ => 1 := funext fun i => Fin.elim0 i
    rw [he, mixedDisc_const, det_one]
    exact zero_lt_one
  | succ n ih =>
    cases n with
    | zero =>
      have he : A = fun _ => A 0 := funext fun i => congrArg A (show i = 0 by omega)
      rw [he, mixedDisc_const]
      exact (ha 0).det_pos
    | succ n =>
      obtain ⟨G, hg, he⟩ := posDef_to_one (ha 0)
      let U := fun k : Fin (n + 1) => Gᵀ * A k.succ * G
      have hpos : 0 < ∑ i : Fin (n + 2), mixedDisc (fun k => omitIndex i (U k)) := by
        refine sum_pos (fun i _ => ih _ fun k => ?_) univ_nonempty
        exact (posDef_congr (ha k.succ) hg).submatrix Fin.succAbove_right_injective
      have hU : vecCons 1 U = fun k => Gᵀ * A k * G := by
        funext k
        exact Fin.cases he.symm (fun _ => rfl) k
      rw [← mixedDisc_one, hU, mixedDisc_congr] at hpos
      exact pos_of_mul_pos_right (pos_of_mul_pos_right hpos (by positivity)) (sq_nonneg _)

theorem posDef_add_eps {B : RealMat} (hb : B.PosSemidef) {t : ℝ} (ht : 0 < t) :
    (B + t • (1 : RealMat)).PosDef :=
  PosDef.posSemidef_add hb (PosDef.one.smul ht)

theorem le_at_zero_of_pos_pencil {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hp : ∀ t : ℝ, 0 < t → f t ≤ g t) :
    f 0 ≤ g 0 :=
  le_of_tendsto_of_tendsto (b := nhdsWithin 0 (Set.Ioi (0 : ℝ)))
    hf.continuousWithinAt.tendsto hg.continuousWithinAt.tendsto
    (Filter.eventually_mem_set.mpr self_mem_nhdsWithin |>.mono hp)

/-- Nonnegativity extends to the closed cone, including singular matrices. -/
theorem mixedDisc_nonneg (A : Fin n → RealMat) (ha : ∀ i, (A i).PosSemidef) :
    0 ≤ mixedDisc A := by
  let V : ℝ → Fin n → RealMat := fun t i => A i + t • (1 : RealMat)
  have hc : Continuous (mixedDisc ∘ V) :=
    continuous_mixedDisc.comp (continuous_pi fun _ =>
      continuous_const.add (continuous_id.smul continuous_const))
  have h := le_at_zero_of_pos_pencil (f := fun _ => 0) continuous_const hc
    (fun t ht => (mixedDisc_pos (V t) (fun i => posDef_add_eps (ha i) ht)).le)
  simpa [V] using h

end AlgebraicLifting.Convex
