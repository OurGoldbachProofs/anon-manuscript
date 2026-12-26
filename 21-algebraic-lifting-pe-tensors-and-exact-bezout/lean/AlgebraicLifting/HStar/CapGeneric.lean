import AlgebraicLifting.LogConcave.FanCone

/-! Generic refinements preserving incidences on coarser caps. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStar.Cap

open Finset Filter Topology Function AlgebraicLifting.Convex AlgebraicLifting.LogConcave AlgebraicLifting.LogConcave.Fan
open scoped Pointwise

variable {d : ℕ} {ρ : Type} [Fintype ρ] {L : ρ → U d} {b s : ρ → ℝ}

/-- Every candidate feasible for s was already feasible for b. -/
def Refines (L : ρ → U d) (b s : ρ → ℝ) :=
  ∀ A, candidate L A s ∈ region L s → candidate L A b ∈ region L b

theorem refinement_near (L : ρ → U d) (b : ρ → ℝ) : ∀ᶠ s in 𝓝 b, Refines L b s := by
  classical
  unfold Refines
  rw [eventually_all]
  intro A
  by_cases hb : candidate L A b ∈ region L b
  · exact Eventually.of_forall fun _ _ => hb
  let S := {s | candidate L A s ∈ region L s}
  have hc : IsClosed S := by
    change IsClosed {s | ∀ i, L i (candidate L A s) ≤ s i}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i =>
      isClosed_le ((L i).comp (candidate L A)).continuous_of_finiteDimensional (continuous_apply i)
  exact (hc.isOpen_compl.eventually_mem (show b ∈ Sᶜ from hb)).mono fun _ ht h => (ht h).elim

theorem generic_refinement (hb : Refines L 1 b) (hs : Refines L b s)
    (hp : ∀ i, 0 < s i) (he : Essential L s) :
    ∃ h, Regular L h ∧ Refines L b h := by
  classical
  have hpos : ∀ᶠ h in 𝓝 s, ∀ i, 0 < h i := by
    rw [eventually_all]
    exact fun i => continuousAt_const.eventually_lt (continuous_apply i).continuousAt (hp i)
  obtain ⟨T,hT,ho,ht⟩ := mem_nhds_iff.mp (hpos.and (he.stable.and (refinement_near L s)))
  let S (p : Set ρ × ρ) := {h | defect L p.1 p.2 h = 0 → defect L p.1 p.2 = 0}
  have hd : Dense (⋂ p, S p) := dense_iInter_of_isOpen
    (fun _ => (defect_open_dense _).1) (fun _ => (defect_open_dense _).2)
  obtain ⟨h,hg,hm⟩ := hd.exists_mem_open ho ⟨_,ht⟩
  obtain ⟨h₁,h₂,h₃⟩ := hT hm
  have hr : Refines L b h := fun A ha => hs A (h₃ A ha)
  exact ⟨h,⟨h₁,h₂,fun A ha => hb A (hr A ha),fun A i => Set.mem_iInter.mp hg (A,i)⟩,hr⟩

/-- A sole tight constraint with positive height can be crossed by a slight dilation. -/
theorem essential_of_touch (hp : ∀ i, 0 < s i)
    (he : ∀ i, ∃ x, L i x = s i ∧ ∀ j, j ≠ i → L j x < s j) : Essential L s := by
  intro i
  obtain ⟨x,hx,h⟩ := he i
  have hh : ∀ᶠ t : ℝ in 𝓝[>] 1, ∀ j, j ≠ i → t * L j x < s j := by
    rw [eventually_all]
    intro j
    by_cases hj : j = i
    · exact Eventually.of_forall fun _ hn => (hn hj).elim
    have hc : Continuous (fun t : ℝ => t * L j x) := by fun_prop
    have hn := hc.continuousAt.eventually_lt (continuousAt_const (y := s j)) (x₀ := (1 : ℝ))
      (by simpa using h _ hj)
    exact (hn.filter_mono nhdsWithin_le_nhds).mono fun _ hu _ => hu
  obtain ⟨t,ht,ht'⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 1, 1 < t from self_mem_nhdsWithin).and hh).exists
  refine ⟨t • x,?_,fun j hj => ?_⟩
  · rw [map_smul,smul_eq_mul,hx]
    exact lt_mul_of_one_lt_left (hp i) ht
  rw [map_smul,smul_eq_mul]
  exact ht' j hj

theorem vertex_extends (hc : IsCompact (region L s)) {x} (hx : x ∈ region L s) :
    ∃ z ∈ (region L s).extremePoints ℝ, active L s x ⊆ active L s z := by
  classical
  let A := (active L s x).toFinset
  obtain ⟨z,hz,hm⟩ := extreme_max hc ⟨_,hx⟩ (∑ i ∈ A, L i)
  have hs := hm x hx
  simp only [LinearMap.sum_apply] at hs
  refine ⟨z,hz,fun i hi => ?_⟩
  by_contra hn
  apply hs.not_gt
  apply sum_lt_sum
  · intro j hj
    exact (hz.1 _).trans (Eq.ge (show L j x = s j from Set.mem_toFinset.mp hj))
  exact ⟨i,Set.mem_toFinset.mpr hi,(lt_of_le_of_ne (hz.1 i) hn).trans_eq (Eq.symm hi)⟩

theorem transfer_tight (hr : Regular L s) (hc : IsCompact (region L 1))
    (hb : Refines L b s) {x} (hx : x ∈ region L s) :
    ∃ z ∈ region L b, active L s x ⊆ active L b z := by
  obtain ⟨y,hy,ha⟩ := vertex_extends (region_body hr.pos hc).compact hx
  have hm : candidate L (active L s y) s ∈ region L s := by rw [candidate_self hy]; exact hy.1
  exact ⟨_,hb _ hm,fun i hi => hr.active_eq hy b _ (ha hi)⟩

omit [Fintype ρ] in
/-- Maximising away from the truncation on each upper facet gives a roof vertex. -/
theorem appears_at_vertex {D : Chamber d ρ} (hs : s ∈ D.C) {i j : ρ} (hne : j ≠ i) :
    ∃ z ∈ (D.K s).extremePoints ℝ, D.L i z = s i ∧ D.L j z ≠ s j := by
  obtain ⟨x,hx,hx'⟩ := D.facet hs i
  have hm : x ∈ D.K s := by
    intro k
    by_cases he : k = i
    · exact he ▸ hx.le
    exact (hx' k he).le
  let F := {y ∈ D.K s | ∀ z ∈ D.K s, D.L i z ≤ D.L i y}
  have hf : IsExposed ℝ (D.K s) F :=
    fun _ => ⟨LinearMap.toContinuousLinearMap (D.L i),rfl⟩
  have hxf : x ∈ F := ⟨hm,fun z hz => (hz i).trans hx.ge⟩
  obtain ⟨z,hz,hu⟩ := extreme_max (hf.isCompact (D.body hs).compact) ⟨_,hxf⟩ (- D.L j)
  have he := hu _ hxf
  rw [LinearMap.neg_apply,LinearMap.neg_apply,neg_le_neg_iff] at he
  exact ⟨_,hf.isExtreme.extremePoints_subset_extremePoints hz,
    le_antisymm (hz.1.1 i) (hx.ge.trans (hz.1.2 _ hm)),(he.trans_lt (hx' j hne)).ne⟩

end AlgebraicLifting.HStar.Cap
