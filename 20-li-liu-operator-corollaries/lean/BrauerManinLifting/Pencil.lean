import BrauerManinLifting.Grid
import BrauerManinLifting.Exterior

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BrauerManinLifting
namespace Pencil
open Module Polynomial Submodule Laurent
variable {F K I J E : Type} [Field F] [Field K] [Algebra F K] [Fintype I] [DecidableEq I]
  [AddCommGroup E] [Module F E]

/-- The projection may discard columns and extend scalars. It is required
only at realizable settings. No independence is assumed for these rows. -/
theorem detect (R : I → E) (L : E →ₗ[F] (I → K[X])) (M : Matrix I I K[X])
    (link : L ∘ R = M.row) (n : ℕ) (hit : read M.det n ≠ 0) :
    finrank F ↥(span F (Set.range R)) = Fintype.card I := by
  have nz : M.det ≠ 0 := by
    intro h
    simp [coefficient,h] at hit
  apply finrank_span_eq_card
  apply LinearIndependent.of_comp L
  rw [link]
  exact (Matrix.linearIndependent_rows_of_det_ne_zero nz).restrict_scalars' F

theorem directions (A : Matrix I I K[X]) (u v : J → I → K[X]) (s : Finset J)
    (z : J → K) (n : ℕ) (hit : read (family A u v s z).det n ≠ 0)
    (R : (J → K) → I → E) (L : E →ₗ[F] (I → K[X]))
    (link : ∀ w, (∀ j, w j = 0 ∨ w j = 1) → L ∘ R w = (family A u v s w).row) :
    ∃ w, (∀ j, w j = 0 ∨ w j = 1) ∧
      finrank F ↥(⨆ i, F ∙ R w i) = Fintype.card I := by
  obtain ⟨w,hw,h⟩ := binary A u v s z n hit
  exact ⟨w,hw,by rw [← span_range_eq_iSup]; exact detect _ L _ (link w hw) n h⟩

/-- A plane may have the same image as other places. The two inclusions
identify the total span, and hence also give the required upper bound. -/
theorem knot {G T : Type} [AddCommGroup G] [Module F G] [FiniteDimensional F G]
    (A : Matrix I I K[X]) (u v : J → I → K[X]) (s : Finset J)
    (z : J → K) (n : ℕ) (hit : read (family A u v s z).det n ≠ 0)
    (R : (J → K) → I → ↥(⋀[F]^2 G)) (L : ↥(⋀[F]^2 G) →ₗ[F] (I → K[X]))
    (D : (J → K) → T → Submodule F G)
    (link : ∀ w, (∀ j, w j = 0 ∨ w j = 1) → L ∘ R w = (family A u v s w).row)
    (active : ∀ w i, R w i ∈ localWedges (D w))
    (budget : ∀ w t, Knot.contribution (D w t) ≤ span F (Set.range (R w))) :
    ∃ w, (∀ j, w j = 0 ∨ w j = 1) ∧
      finrank F ((⋀[F]^2 G) ⧸ localWedges (D w)) + Fintype.card I =
        (finrank F G).choose 2 := by
  obtain ⟨w,hw,h⟩ := directions A u v s z n hit R L link
  have eq : localWedges (D w) = span F (Set.range (R w)) := by
    refine le_antisymm (iSup_le (budget w)) (span_le.mpr ?_)
    rintro _ ⟨i,rfl⟩
    exact active w i
  refine ⟨w,hw,?_⟩
  have b := Knot.balance (D w)
  rw [← span_range_eq_iSup,← eq] at h
  rwa [h] at b

theorem odd (A : Matrix I I K[X]) (B : J → Matrix I I K[X]) (s : Finset J)
    (small : ∀ j, thin (B j)) (hp : (2:K) ≠ 0) (z : J → K) (n : ℕ)
    (hit : read (joint A B s z).det n ≠ 0)
    (R : (J → K) → I → E) (L : E →ₗ[F] (I → K[X]))
    (link : ∀ w, (∀ j, w j = 0 ∨ w j = 1 ∨ w j = -1) → L ∘ R w = (joint A B s w).row) :
    ∃ w, (∀ j, w j = 0 ∨ w j = 1 ∨ w j = -1) ∧
      finrank F ↥(span F (Set.range (R w))) = Fintype.card I := by
  obtain ⟨w,hw,h⟩ := descend A B s small hp z n hit
  have g := fun j => (hw j).1
  exact ⟨w,g,detect _ L _ (link w g) n h⟩

end Pencil

end BrauerManinLifting
