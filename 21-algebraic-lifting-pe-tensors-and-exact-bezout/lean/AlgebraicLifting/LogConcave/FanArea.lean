import AlgebraicLifting.LogConcave.FacetFormula
import AlgebraicLifting.LogConcave.Variation

/-! Mixed areas of facets and monotonicity under moving a different support plane. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.LogConcave.Fan

open Finset Filter Topology Function AlgebraicLifting.Convex
open scoped Pointwise

variable {n : ℕ} {ρ : Type}

open MeasureTheory MixedVolume Facet

theorem variation_mono {P Q R : Shape n} [NeZero n]
    (p : Body P) (q : Body Q) (r : Body R) (h : Q ⊆ R) :
    variation P Q ≤ variation P R := by
  refine le_of_tendsto_of_tendsto (first_variation p q) (first_variation p r) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hm : volume.real (P + t • Q) ≤ volume.real (P + t • R) :=
    measureReal_mono (Set.add_subset_add Set.Subset.rfl (Set.smul_set_mono h))
      (p.add (r.smul t)).compact.measure_ne_top
  exact div_le_div_of_nonneg_right (sub_le_sub_right hm _) (show 0 < t from ht).le

theorem mixed_area (P Q : Shape 2) : variation P Q = mixedVolume ![Q,P] := by
  rw [variation,term,coeff_one _ _ 0]
  have he : update (fun _ => P) (0 : Fin 2) Q = ![Q,P] := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  norm_num [Nat.factorial]
  ring

variable {D : Chamber 2 ρ} {e : ρ → FacetCoordinates 2} {r h k : ρ → ℝ}

def areaVector (D : Chamber 2 ρ) (e : ρ → FacetCoordinates 2)
    (r k : ρ → ℝ) (i : ρ) : ℝ :=
  facetFactor (e i) * mixedVolume ![face D (e i) i k,face D (e i) i r]

variable [Fintype ρ]

theorem area_formula (he : ∀ i t y, D.L i (e i (t,y)) = t)
    (hr : r ∈ D.C) (hh : h ∈ D.C) (hk : k ∈ D.C) :
    mixedVolume ![D.K h,D.K k,D.K r] = h ⬝ᵥ areaVector D e r k := by
  classical
  have hg (j : Fin 2) : ![k,r] j ∈ D.C := by
    fin_cases j
    · exact hk
    exact hr
  have ha := Facet.assemble hg hh he
  have heq : Fin.cons (D.K h) (fun j => D.K (![k,r] j)) = ![D.K h,D.K k,D.K r] := by
    funext j
    fin_cases j <;> rfl
  rw [Facet.value,heq] at ha
  refine ha.trans (sum_congr rfl fun i _ => ?_)
  unfold areaVector
  have heq' : (fun j => face D (e i) i (![k,r] j)) =
      ![face D (e i) i k,face D (e i) i r] := by
    funext j
    fin_cases j <;> rfl
  rw [heq']

theorem area_symm (he : ∀ i t y, D.L i (e i (t,y)) = t)
    (hr : r ∈ D.C) (hh : h ∈ D.C) (hk : k ∈ D.C) :
    h ⬝ᵥ areaVector D e r k = k ⬝ᵥ areaVector D e r h := by
  rw [← area_formula he hr hh hk,← area_formula he hr hk hh,← form_three,← form_three]
  exact pair_symm (by decide) _ _ _

theorem area_mono [DecidableEq ρ] (he : ∀ i t y, D.L i (e i (t,y)) = t)
    (hr : r ∈ D.C) {i j : ρ} (hij : i ≠ j) {t : ℝ} (ht : 0 ≤ t)
    (hm : move r j t ∈ D.C) :
    areaVector D e r r i ≤ areaVector D e r (move r j t) i := by
  have hu : face D (e i) i r ⊆ face D (e i) i (move r j t) := by
    intro y hy
    change e i (move r j t i,y) ∈ D.K (move r j t)
    rw [move_other hij]
    exact move_mono D _ j ht hy
  have hb := (Facet.body (he i) hr).1
  have h := variation_mono hb hb (Facet.body (he i) hm).1 hu
  rw [mixed_area,mixed_area] at h
  exact mul_le_mul_of_nonneg_left h (facetFactor_pos _).le

end AlgebraicLifting.LogConcave.Fan
