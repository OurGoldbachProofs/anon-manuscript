import AlgebraicLifting.LogConcave.FanPolar

/-! Perturb support numbers off finitely many hyperplanes, preserving feasibility at the limit. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.LogConcave.Fan

open Finset Filter Topology Function AlgebraicLifting.Convex
open scoped Pointwise

variable {n : ℕ} {ρ : Type}

variable {L : ρ → U n} {s h : ρ → ℝ}

theorem Essential.touch (hs : Essential L s) (hp : ∀ i, 0 < s i) (i : ρ) :
    ∃ x ∈ region L s, L i x = s i := by
  obtain ⟨u,hu,hj⟩ := hs i
  have ha := (hp i).trans hu
  have he : L i ((s i / L i u) • u) = s i := by
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ ha.ne']
  refine ⟨_,fun j => ?_,he⟩
  by_cases e : j = i
  · exact e ▸ he.le
  rw [map_smul,smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left (hj j e).le (div_pos (hp i) ha).le).trans
    (mul_le_of_le_one_left (hp j).le ((div_lt_one ha).mpr hu).le)

/-- The defect of a candidate vertex at a specified row is linear in the support numbers. -/
def defect (L : ρ → U n) (A : Set ρ) (i : ρ) : (ρ → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.proj i - (L i).comp (candidate L A)

theorem defect_apply (L : ρ → U n) (A : Set ρ) (i : ρ) (h : ρ → ℝ) :
    defect L A i h = h i - L i (candidate L A h) := rfl

structure Regular (L : ρ → U n) (s : ρ → ℝ) : Prop where
  pos : ∀ i, 0 < s i
  essential : Essential L s
  persists : ∀ A, candidate L A s ∈ region L s → candidate L A 1 ∈ region L 1
  generic : ∀ A i, defect L A i s = 0 → defect L A i = 0

variable [Fintype ρ]

theorem Essential.stable (he : Essential L s) :
    ∀ᶠ h in 𝓝 s, Essential L h := by
  unfold Essential
  rw [eventually_all]
  intro i
  obtain ⟨u,hu,hv⟩ := he i
  have ha := (continuous_apply i).continuousAt.eventually_lt continuousAt_const hu
  have hb : ∀ᶠ h in 𝓝 s, ∀ j, j ≠ i → L j u < h j := by
    rw [eventually_all]
    intro j
    by_cases hj : j = i
    · exact Eventually.of_forall fun _ h => (h hj).elim
    exact (continuousAt_const.eventually_lt (continuous_apply j).continuousAt
      (hv j hj)).mono fun _ h _ => h
  exact (ha.and hb).mono fun _ h => ⟨u,h⟩

theorem defect_open_dense (f : (ρ → ℝ) →ₗ[ℝ] ℝ) :
    IsOpen {h | f h = 0 → f = 0} ∧ Dense {h | f h = 0 → f = 0} := by
  by_cases he : f = 0
  · simp [he]
  have hm : {h | f h = 0 → f = 0} = (f.ker : Set (ρ → ℝ))ᶜ := by
    ext h
    simp [he]
  rw [hm]
  refine ⟨f.ker.isClosed_of_finiteDimensional.isOpen_compl,
    interior_eq_empty_iff_dense_compl.mp ?_⟩
  by_contra h
  exact he (LinearMap.ker_eq_top.mp
    (f.ker.eq_top_of_nonempty_interior' (Set.nonempty_iff_ne_empty.mpr h)))

theorem regular_exists (he : Essential L 1) : ∃ s, Regular L s := by
  classical
  have hstable : ∀ᶠ h in 𝓝 (1 : ρ → ℝ), ∀ A, candidate L A h ∈ region L h →
      candidate L A 1 ∈ region L 1 := by
    rw [eventually_all]
    intro A
    by_cases h : candidate L A 1 ∈ region L 1
    · exact Eventually.of_forall fun _ _ => h
    change ¬∀ i, L i (candidate L A 1) ≤ (1 : ρ → ℝ) i at h
    push Not at h
    obtain ⟨i,hi⟩ := h
    have hc := ((L i).comp (candidate L A)).continuous_of_finiteDimensional
    have ha := (continuous_apply i).continuousAt.eventually_lt hc.continuousAt hi
    exact ha.mono fun _ hh hc => (hh.not_ge (hc i)).elim
  have hpos : ∀ᶠ h in 𝓝 (1 : ρ → ℝ), ∀ i, 0 < h i := by
    rw [eventually_all]
    exact fun i => continuousAt_const.eventually_lt (continuous_apply i).continuousAt zero_lt_one
  obtain ⟨T,hT,ho,ht⟩ := mem_nhds_iff.mp (hpos.and (he.stable.and hstable))
  let S (p : Set ρ × ρ) := {h | defect L p.1 p.2 h = 0 → defect L p.1 p.2 = 0}
  have hd : Dense (⋂ p, S p) := dense_iInter_of_isOpen
    (fun _ => (defect_open_dense _).1) (fun _ => (defect_open_dense _).2)
  obtain ⟨s,hs,hm⟩ := hd.exists_mem_open ho ⟨_,ht⟩
  obtain ⟨h₁,h₂,h₃⟩ := hT hm
  exact ⟨s,h₁,h₂,h₃,fun A i => Set.mem_iInter.mp hs (A,i)⟩

theorem region_body (hh : ∀ i, 0 < h i) (hc : IsCompact (region L 1)) : Body (region L h) := by
  refine ⟨?_,region_convex _ _,0,region_zero _ hh⟩
  obtain ⟨a,ha⟩ := (Set.finite_range h).bddAbove
  have hs : region L h ⊆ region L ((max a 1) • 1) := by
    intro x hx i
    rw [Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
    exact (hx i).trans ((ha (Set.mem_range_self i)).trans (le_max_left _ _))
  rw [region_scale _ _ (lt_of_lt_of_le zero_lt_one (le_max_right _ _))] at hs
  exact (hc.smul _).of_isClosed_subset (region_closed _ _) hs

end AlgebraicLifting.LogConcave.Fan
