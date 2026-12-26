import AlgebraicLifting.LogConcave.FanArea

/-! The symmetric mixed-volume matrix for three-dimensional support numbers. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.LogConcave.Fan

open Finset Filter Topology Function AlgebraicLifting.Convex
open scoped Pointwise

variable {n : ℕ} {ρ : Type}

open Matrix MixedVolume Facet

variable [Fintype ρ] [DecidableEq ρ]
  {D : Chamber 2 ρ} {e : ρ → FacetCoordinates 2} {r h k : ρ → ℝ} {t : ℝ}

def areaMatrix (D : Chamber 2 ρ) (e : ρ → FacetCoordinates 2)
    (r : ρ → ℝ) (t : ℝ) : Matrix ρ ρ ℝ :=
  Matrix.of fun i j => (areaVector D e r (move r i t) j - areaVector D e r r j) / t

theorem move_all (hr : r ∈ D.C) : ∃ t : ℝ, 0 < t ∧ ∀ i, move r i t ∈ D.C := by
  have h : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, move r i t ∈ D.C := eventually_all.mpr (eventually_move hr)
  exact ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (h.filter_mono nhdsWithin_le_nhds)).exists

variable (he : ∀ i t y, D.L i (e i (t,y)) = t) (hr : r ∈ D.C)
  (ht : 0 < t) (hm : ∀ i, move r i t ∈ D.C)

include he hr ht hm

/-- The finite difference is independent of the admissible step on the whole chamber. -/
theorem area_mulVec (hk : k ∈ D.C) :
    areaMatrix D e r t *ᵥ k = areaVector D e r k := by
  funext i
  have heq : (areaMatrix D e r t *ᵥ k) i =
      ((areaVector D e r (move r i t) - areaVector D e r r) ⬝ᵥ k) / t := by
    rw [mulVec,dotProduct,dotProduct,sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [areaMatrix,of_apply,Pi.sub_apply,div_mul_eq_mul_div]
  rw [heq,dotProduct_comm,dotProduct_sub,area_symm he hr hk (hm i),area_symm he hr hk hr,
    move,add_dotProduct,single_dotProduct,add_sub_cancel_left,mul_div_cancel_left₀ _ ht.ne']

theorem areaMatrix_symm : (areaMatrix D e r t).IsSymm := by
  apply IsSymm.ext
  intro i j
  have ha := congrFun (area_mulVec he hr ht hm (hm j)) i
  rw [move,mulVec_add,Pi.add_apply,area_mulVec he hr ht hm hr,mulVec,dotProduct_single] at ha
  change _ + areaMatrix D e r t i j * t = areaVector D e r (move r j t) i at ha
  apply (div_eq_iff ht.ne').mpr
  exact sub_eq_iff_eq_add'.mpr ha.symm

theorem areaMatrix_offdiag (i j : ρ) (hij : i ≠ j) : 0 ≤ areaMatrix D e r t i j :=
  div_nonneg (sub_nonneg.mpr (area_mono he hr hij.symm ht.le (hm i))) ht.le

theorem areaMatrix_represents (hh : h ∈ D.C) (hk : k ∈ D.C) :
    mixedVolume ![D.K h,D.K k,D.K r] = h ⬝ᵥ (areaMatrix D e r t *ᵥ k) := by
  rw [area_mulVec he hr ht hm hk,area_formula he hr hh hk]

end AlgebraicLifting.LogConcave.Fan
