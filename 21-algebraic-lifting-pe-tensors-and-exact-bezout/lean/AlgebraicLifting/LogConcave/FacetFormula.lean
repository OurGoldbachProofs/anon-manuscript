import AlgebraicLifting.LogConcave.FacetPolarization
import AlgebraicLifting.LogConcave.Slots

/-! The support-number formula for mixed volume. A finite sum of
independent coordinate perturbations realizes uniform scaling. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.LogConcave

open MeasureTheory Measure Filter Topology Finset MixedVolume AlgebraicLifting.Convex
open scoped Pointwise
variable {n : ℕ} {ρ : Type}

namespace Facet

variable {D : Chamber n ρ} {g : Fin n → ρ → ℝ} {h : ρ → ℝ}

def value (D : Chamber n ρ) (g : Fin n → ρ → ℝ) (h : ρ → ℝ) :=
  mixedVolume (Fin.cons (D.K h) (fun j => D.K (g j)))

theorem value_add (hg : ∀ j, g j ∈ D.C) (hh : h ∈ D.C) {k} (hk : k ∈ D.C) :
    value D g (h+k) = value D g h + value D g k := by
  have hb := cons_bodies (fun j => D.body (hg j)) (D.body hh)
  have he := mixed_add hb 0 (D.body hh) (D.body hk)
  simp only [Fin.update_cons_zero,← D.sum_eq hh hk] at he
  exact he

theorem value_scale (hg : ∀ j, g j ∈ D.C) (hh : h ∈ D.C) {r : ℝ} (hr : 0 < r) :
    value D g (r • h) = r * value D g h := by
  have hb := cons_bodies (fun j => D.body (hg j)) (D.body hh)
  have he := mixed_smul hb 0 (D.body hh) hr.le
  simp only [Fin.update_cons_zero,← D.scale_eq hh hr] at he
  exact he

theorem value_sum (hg : ∀ j, g j ∈ D.C) (hh : h ∈ D.C)
    {f : ρ → ρ → ℝ} (hf : ∀ i, f i ∈ D.C) (s : Finset ρ) :
    value D g (h + ∑ i ∈ s, f i) = value D g h + ∑ i ∈ s, value D g (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [sum_insert hj,sum_insert hj,add_left_comm,add_left_comm (value D g h),
      value_add hg (hf j) (Chamber.sum_with hh hf s).1,ih]

variable [Fintype ρ] [DecidableEq ρ]

theorem move_sum (h : ρ → ℝ) (t : ℝ) :
    h + ∑ i, move h i (h i * t) = (1 + (Fintype.card ρ : ℝ) + t) • h := by
  funext j
  rw [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  simp only [move,Pi.add_apply,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    sum_pi_single j (fun i => h i*t),mem_univ,↓reduceIte]
  ring

theorem move_value (hg : ∀ j, g j ∈ D.C) (hh : h ∈ D.C) {t : ℝ} (ht : 0 ≤ t)
    (hm : ∀ i, move h i (h i*t) ∈ D.C) :
    value D g h + ∑ i, value D g (move h i (h i*t)) =
      (1 + (Fintype.card ρ : ℝ) + t) * value D g h := by
  rw [← value_sum hg hh hm,move_sum,value_scale hg hh (by positivity)]

theorem weighted_derivative (hg : ∀ j, g j ∈ D.C) (hh : h ∈ D.C)
    {i : ρ} {e : FacetCoordinates n} (he : ∀ t y, D.L i (e (t,y)) = t) :
    HasDerivWithinAt (fun t => value D g (move h i (h i*t)))
      (h i * (facetFactor e * mixedVolume (fun j => face D e i (g j)))) (Set.Ioi 0) 0 := by
  have hd : HasDerivWithinAt (fun t => h i * t) (h i) (Set.Ioi 0) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).const_mul (h i)).hasDerivWithinAt (s := Set.Ioi 0)
  rw [mul_comm]
  exact (mixed_derivative he hh hg).comp_of_eq 0 hd
    (fun _ ht => mul_pos (D.pos hh i) ht) (mul_zero _).symm

theorem assemble (hg : ∀ j, g j ∈ D.C) (hh : h ∈ D.C)
    {e : ρ → FacetCoordinates n} (he : ∀ i t y, D.L i (e i (t,y)) = t) :
    value D g h =
      ∑ i, h i * (facetFactor (e i) * mixedVolume (fun j => face D (e i) i (g j))) := by
  let f := fun t => value D g h + ∑ i, value D g (move h i (h i*t))
  let c := 1 + (Fintype.card ρ : ℝ)
  have h₁ : HasDerivWithinAt f
      (∑ i, h i * (facetFactor (e i) * mixedVolume (fun j => face D (e i) i (g j))))
      (Set.Ioi 0) 0 :=
    (HasDerivWithinAt.fun_sum (u := univ) (fun i _ => weighted_derivative hg hh (he i))).const_add _
  have hr : HasDerivWithinAt (fun t => (c+t)*value D g h) (value D g h) (Set.Ioi 0) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_add c).mul_const (value D g h)).hasDerivWithinAt
      (s := Set.Ioi 0)
  have h₂ : HasDerivWithinAt f (value D g h) (Set.Ioi 0) 0 := by
    refine hr.congr_of_eventuallyEq ?_ ?_
    · have hmem : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, move h i (h i*t) ∈ D.C := by
        refine eventually_all.mpr fun i => ?_
        have ht : Tendsto (fun t : ℝ => h i*t) (𝓝 0) (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := h i)).mul (tendsto_id (x := 𝓝 (0:ℝ)))
        exact ht.eventually (eventually_move hh i)
      filter_upwards [self_mem_nhdsWithin,hmem.filter_mono nhdsWithin_le_nhds] with t ht hm
      exact move_value hg hh (le_of_lt ht) hm
    exact move_value hg hh le_rfl (fun i => by rw [mul_zero,move_zero]; exact hh)
  exact (h₂.derivWithin (uniqueDiffWithinAt_Ioi 0)).symm.trans
    (h₁.derivWithin (uniqueDiffWithinAt_Ioi 0))

end Facet

/-- A single family of coordinate choices works throughout the chamber.
The polarization convention uses unnormalized mixed volume in both dimensions. -/
theorem facet_formula [Fintype ρ] (D : Chamber n ρ) (hC : D.C.Nonempty) :
    ∃ (c : ρ → ℝ) (F : ρ → (ρ → ℝ) → Set (Fin n → ℝ)), (∀ i, 0 < c i) ∧
      (∀ i h, h ∈ D.C → Body (F i h) ∧ 0 < volume.real (F i h)) ∧
      (∀ i h k, h ∈ D.C → k ∈ D.C → F i (h+k) = F i h + F i k) ∧
      (∀ i h (t : ℝ), h ∈ D.C → 0 < t → F i (t • h) = t • F i h) ∧
      ∀ (h : ρ → ℝ) (g : Fin n → ρ → ℝ), h ∈ D.C → (∀ j, g j ∈ D.C) →
        mixedVolume (Fin.cons (D.K h) (fun j => D.K (g j))) =
          ∑ i, h i * (c i * mixedVolume (fun j => F i (g j))) := by
  classical
  choose e he using fun i => exists_facetCoordinates (D.L i) (D.nonzero hC i)
  exact ⟨fun i => facetFactor (e i),fun i => face D (e i) i,fun i => facetFactor_pos _,
    fun i _ hh => Facet.body (he i) hh,fun i _ _ hh hk => Facet.add (he i) hh hk,
    fun _ _ _ hh ht => Facet.scale hh ht,fun _ _ hh hg => Facet.assemble hg hh he⟩

end AlgebraicLifting.LogConcave
