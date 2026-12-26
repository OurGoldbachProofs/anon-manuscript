import AlgebraicLifting.LogConcave.FacetGeometry

/-! Two prisms enclosing the layer added when one supporting plane moves.
An interior point of the facet supplies the common dilation center. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.LogConcave

open MeasureTheory Measure Filter Topology Finset MixedVolume AlgebraicLifting.Convex
open scoped Pointwise
variable {n : ℕ} {ρ : Type}

namespace Facet

variable {D : Chamber n ρ} {e : FacetCoordinates n} {i : ρ} {h k : ρ → ℝ}
  (he : ∀ t y, D.L i (e (t,y)) = t)

variable [DecidableEq ρ]

def move (h : ρ → ℝ) (i : ρ) (t : ℝ) := h + Pi.single i t

theorem move_self (h : ρ → ℝ) (i : ρ) (t : ℝ) : move h i t i = h i + t := by
  simp [move]

theorem move_other {j : ρ} (hj : j ≠ i) (h : ρ → ℝ) (t : ℝ) : move h i t j = h j := by
  simp [move,Pi.single_eq_of_ne hj]

theorem move_mono (D : Chamber n ρ) (h : ρ → ℝ) (i : ρ) {t : ℝ} (ht : 0 ≤ t) :
    D.K h ⊆ D.K (move h i t) := by
  intro x hx j
  by_cases hj : j = i
  · subst j; rw [move_self]; exact le_add_of_le_of_nonneg (hx i) ht
  rw [move_other hj]
  exact hx j

include he

theorem layer_iff (h : ρ → ℝ) (t s : ℝ) (v : Fin n → ℝ) :
    e (s,v) ∈ D.K (move h i t) \ D.K h ↔
      s ∈ Set.Ioc (h i) (h i+t) ∧ ∀ j, j ≠ i → D.L j (e (s,v)) ≤ h j := by
  constructor
  · rintro ⟨hm,hn⟩
    have hj (j) (hji : j ≠ i) := (hm j).trans_eq (move_other hji h t)
    have hs := hm i
    rw [he,move_self] at hs
    refine ⟨⟨lt_of_not_ge fun hh => hn ?_,hs⟩,hj⟩
    intro j
    by_cases heq : j = i
    · subst j; rw [he]; exact hh
    exact hj j heq
  rintro ⟨⟨hl,hu⟩,hj⟩
  refine ⟨?_,fun hn => hl.not_ge ((he s v).symm.trans_le (hn i))⟩
  intro j
  by_cases heq : j = i
  · subst j; rw [he,move_self]; exact hu
  rw [move_other heq]
  exact hj j heq

variable {u : Fin n → ℝ} {δ a t : ℝ}
  (hu : ∀ s : ℝ, |s| ≤ δ → ∀ j, j ≠ i → D.L j (e (h i+s,u)) ≤ h j)
  (ha : 0 < a) (ht : a * δ = t)

include hu ha ht

theorem lower (ha' : a ≤ 1) :
    prism e (h i) t (shiftedScale (face D e i h) u (1-a) a) ⊆
      D.K (move h i t) \ D.K h := by
  intro x hx
  obtain ⟨⟨s,v⟩,rfl⟩ := e.surjective x
  rw [prism,Set.mem_preimage,e.symm_apply_apply] at hx
  obtain ⟨hs,hv⟩ := hx
  change s ∈ Set.Ioc (h i) (h i+t) at hs
  change v ∈ (fun w => a • u + w) '' ((1-a) • face D e i h) at hv
  obtain ⟨_,⟨y,hy,rfl⟩,rfl⟩ := hv
  refine (layer_iff he _ _ _ _).mpr ⟨hs,?_⟩
  let b := (s-h i)/a
  have hb : a*b = s-h i := mul_div_cancel₀ _ ha.ne'
  have hδ : |b| ≤ δ := by
    rw [abs_of_pos (div_pos (sub_pos.mpr hs.1) ha)]
    exact (div_le_iff₀ ha).mpr (by rw [mul_comm,ht]; exact sub_le_iff_le_add'.mpr hs.2)
  have heq : (s,a • u + (1-a) • y) =
      a • (h i+b,u) + (1-a) • (h i,y) := by
    refine Prod.ext ?_ rfl
    change s = a*(h i+b) + (1-a)*h i
    linarith
  intro j hj
  rw [heq,map_add,map_smul,map_smul,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  calc
    _ ≤ a * h j + (1-a) * h j :=
      add_le_add (mul_le_mul_of_nonneg_left (hu b hδ j hj) ha.le)
        (mul_le_mul_of_nonneg_left (hy j) (sub_nonneg.mpr ha'))
    _ = _ := by ring

theorem upper :
    D.K (move h i t) \ D.K h ⊆
      prism e (h i) t (shiftedScale (face D e i h) u (1+a) (-a)) := by
  intro x hx
  obtain ⟨⟨s,v⟩,rfl⟩ := e.surjective x
  obtain ⟨hs,hv⟩ := (layer_iff he _ _ _ _).mp hx
  rw [prism,Set.mem_preimage,e.symm_apply_apply]
  refine ⟨hs,?_⟩
  let b := (s-h i)/a
  have hb : a*b = s-h i := mul_div_cancel₀ _ ha.ne'
  have hδ : |-b| ≤ δ := by
    rw [abs_neg,abs_of_pos (div_pos (sub_pos.mpr hs.1) ha)]
    exact (div_le_iff₀ ha).mpr (by rw [mul_comm,ht]; exact sub_le_iff_le_add'.mpr hs.2)
  have ha' : 0 < 1+a := by positivity
  let y := (1+a)⁻¹ • (v + a • u)
  have hy : (1+a) • y = v + a • u := smul_inv_smul₀ ha'.ne' _
  have heq : (1+a) • (h i,y) = (s,v) + a • (h i + -b,u) := by
    refine Prod.ext ?_ hy
    change (1+a)*h i = s + a*(h i + -b)
    linarith
  change v ∈ (fun w => -a • u + w) '' ((1+a) • face D e i h)
  refine ⟨(1+a) • y,Set.mem_smul_set.mpr ⟨y,?_,rfl⟩,?_⟩
  · intro j
    by_cases hji : j = i
    · subst j; exact (he _ _).le
    apply le_of_mul_le_mul_left _ ha'
    rw [← smul_eq_mul,← map_smul,← map_smul,heq,map_add,map_smul,map_add,map_smul,smul_eq_mul]
    calc
      _ ≤ h j + a * h j :=
        add_le_add (hv j hji) (mul_le_mul_of_nonneg_left (hu _ hδ j hji) ha.le)
      _ = _ := by ring
  simp [hy,neg_smul,add_comm v]

end Facet

end AlgebraicLifting.LogConcave
