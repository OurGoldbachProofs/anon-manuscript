import AlgebraicLifting.LogConcave.Pencil
import AlgebraicLifting.LogConcave.Tangent

/-! Alexandrov–Fenchel in dimension three, and in any dimension with
the same body repeated in all the fixed positions. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.LogConcave

open MeasureTheory Filter Topology Finset MixedVolume AlgebraicLifting.Convex Function
open scoped Pointwise
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P Q R X Y Z : Set (ι → ℝ)} {i j : ι}

/-- Let the reference body X = R + t Q approach R. The quadratic form at X
has a genuine convex representative of the tangent variation. -/
theorem repeated (hij : i ≠ j) (p : Body P) (q : Body Q) (r : Body R) :
    form i j R P P * form i j R Q Q ≤ form i j R P Q ^ 2 := by
  refine le_of_tendsto_of_tendsto
    ((form_right i j r q p p).mul (form_right i j r q q q))
    ((form_right i j r q p q).pow 2) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact tangent_determinant hij r p q (show 0 < t from ht) rfl

/-- A two-variable bound for the second coefficients in every dimension. -/
theorem second_coefficients (hij : i ≠ j) (p : Body P) (q : Body Q) (r : Body R) :
    mixedCoeff R P 2 * mixedCoeff R Q 2 ≤ form i j R P Q ^ 2 := by
  rw [← form_two hij, ← form_two hij]
  exact repeated hij p q r

section Three
variable {A B C : Set (Fin 3 → ℝ)}

theorem form_three (A B C : Set (Fin 3 → ℝ)) :
    form 0 1 C A B = mixedVolume ![A, B, C] := by
  unfold form pair
  apply congrArg (mixedVolume (ι := Fin 3))
  funext i
  fin_cases i <;> rfl

/-- The full three-dimensional inequality for nonempty compact convex sets,
including sets with empty interior. The convention here is six times
the normalized mixed volume in each of the three factors. -/
theorem alexandrov_fenchel (a : Body A) (b : Body B) (c : Body C) :
    mixedVolume ![A, A, C] * mixedVolume ![B, B, C] ≤ mixedVolume ![A, B, C] ^ 2 := by
  simp only [← form_three]
  exact repeated (by decide) a b c

end Three
end AlgebraicLifting.LogConcave
