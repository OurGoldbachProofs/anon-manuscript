import AlgebraicLifting.LogConcave.FacetCoordinates

/-! Each supporting plane gives a full-dimensional body in one fewer
coordinate. Taking a fixed facet commutes with chamber addition and scaling. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.LogConcave

open MeasureTheory Measure Filter Topology Finset MixedVolume AlgebraicLifting.Convex
open scoped Pointwise
variable {n : ℕ} {ρ : Type}

theorem Chamber.nonzero (D : Chamber n ρ) (hc : D.C.Nonempty) (i : ρ) : D.L i ≠ 0 := by
  obtain ⟨h,hh⟩ := hc
  obtain ⟨x,hx,_⟩ := D.facet hh i
  intro hzero
  rw [hzero,LinearMap.zero_apply] at hx
  exact (D.pos hh i).ne hx

def face (D : Chamber n ρ) (e : FacetCoordinates n) (i : ρ) (h : ρ → ℝ) :=
  {y | e (h i,y) ∈ D.K h}

namespace Facet

variable {D : Chamber n ρ} {e : FacetCoordinates n} {i : ρ} {h k : ρ → ℝ}
  (he : ∀ t y, D.L i (e (t,y)) = t)

include he

theorem normal (x : Fin (n+1) → ℝ) : D.L i x = (e.symm x).1 := by
  have h := he (e.symm x).1 (e.symm x).2
  rwa [Prod.mk.eta,e.apply_symm_apply] at h

theorem coordinates_of {x : Fin (n+1) → ℝ} (hx : D.L i x = h i) :
    e (h i,(e.symm x).2) = x := by
  rw [← hx,normal he,Prod.mk.eta,e.apply_symm_apply]

theorem compact (hh : h ∈ D.C) : IsCompact (face D e i h) := by
  have hL := (D.L i).continuous_of_finiteDimensional
  have hf := (D.body hh).compact.inter_right (isClosed_eq hL (continuous_const (y := h i)))
  have hs : Continuous e.symm := e.symm.toLinearMap.continuous_of_finiteDimensional
  have heq : face D e i h =
      (fun x => (e.symm x).2) '' (D.K h ∩ {x | D.L i x = h i}) := by
    ext y
    constructor
    · intro hy
      exact ⟨e (h i,y),⟨hy,he _ _⟩,by simp⟩
    rintro ⟨x,⟨hx,ht⟩,rfl⟩
    change e (h i,(e.symm x).2) ∈ D.K h
    rwa [coordinates_of he (h := h) ht]
  rw [heq]
  exact hf.image hs.snd

omit he in
theorem convex (hh : h ∈ D.C) (i : ρ) (e : FacetCoordinates n) : Convex ℝ (face D e i h) := by
  intro x hx y hy a b ha hb hab
  change e (h i,a • x + b • y) ∈ D.K h
  have hid : (h i,a • x + b • y) = a • (h i,x) + b • (h i,y) := by
    refine Prod.ext ?_ rfl
    change h i = a * h i + b * h i
    rw [← add_mul,hab,one_mul]
  rw [hid,map_add,map_smul,map_smul]
  exact (D.body hh).convex hx hy ha hb hab

theorem add (hh : h ∈ D.C) (hk : k ∈ D.C) :
    face D e i (h+k) = face D e i h + face D e i k := by
  ext y
  constructor
  · intro hy
    change e ((h+k) i,y) ∈ region D.L (h+k) at hy
    rw [D.sum_eq hh hk] at hy
    obtain ⟨a,ha,b,hb,hab⟩ := Set.mem_add.mp hy
    have hn : D.L i a + D.L i b = h i + k i := by rw [← map_add,hab,he]; rfl
    have ha' := ha i
    have hb' := hb i
    refine Set.mem_add.mpr ⟨(e.symm a).2,?_,(e.symm b).2,?_,?_⟩
    · change e (h i,(e.symm a).2) ∈ D.K h
      rwa [coordinates_of he (h := h) (x := a) (by linarith)]
    · change e (k i,(e.symm b).2) ∈ D.K k
      rwa [coordinates_of he (h := k) (x := b) (by linarith)]
    have heq := congrArg e.symm hab
    rw [map_add,e.symm_apply_apply] at heq
    exact congrArg Prod.snd heq
  rintro ⟨a,ha,b,hb,rfl⟩
  change e ((h+k) i,a+b) ∈ region D.L (h+k)
  rw [D.sum_eq hh hk]
  exact Set.mem_add.mpr ⟨_,ha,_,hb,(map_add e (h i,a) (k i,b)).symm⟩

omit he in
theorem scale (hh : h ∈ D.C) {t : ℝ} (ht : 0 < t) :
    face D e i (t • h) = t • face D e i h := by
  ext y
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne']
  change e ((t • h) i,y) ∈ region D.L (t • h) ↔ e (h i,t⁻¹ • y) ∈ D.K h
  rw [D.scale_eq hh ht,Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne',← map_smul]
  simp [Prod.smul_mk,ht.ne']

variable [Fintype ρ]

theorem room (hh : h ∈ D.C) :
    ∃ u, ∀ᶠ p in 𝓝 (h i,u), ∀ j, j ≠ i → D.L j (e p) < h j := by
  obtain ⟨x,hx,hj⟩ := D.facet hh i
  refine ⟨(e.symm x).2,eventually_all.mpr fun j => ?_⟩
  by_cases hji : j = i
  · exact Eventually.of_forall fun _ h => (h hji).elim
  have hc : Continuous (fun p => D.L j (e p)) :=
    (D.L j).continuous_of_finiteDimensional.comp e.toLinearMap.continuous_of_finiteDimensional
  have hlt : D.L j (e (h i,(e.symm x).2)) < h j := by
    rw [coordinates_of he hx]
    exact hj j hji
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hlt)] with p hp
  exact fun _ => hp

theorem body (hh : h ∈ D.C) :
    Body (face D e i h) ∧ 0 < volume.real (face D e i h) := by
  obtain ⟨u,hu⟩ := room he hh
  have hi : (interior (face D e i h)).Nonempty := by
    refine ⟨u,mem_interior_iff_mem_nhds.mpr ?_⟩
    have ht : Tendsto (fun y => (h i,y)) (𝓝 u) (𝓝 (h i,u)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [ht.eventually hu] with p hp
    intro j
    by_cases hj : j = i
    · subst j; exact (he _ _).le
    exact (hp j hj).le
  exact ⟨⟨compact he hh,convex hh i e,hi.mono interior_subset⟩,
    ENNReal.toReal_pos (measure_pos_of_nonempty_interior _ hi).ne' (compact he hh).measure_ne_top⟩

theorem clearance (hh : h ∈ D.C) :
    ∃ u, ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, |s| ≤ δ → ∀ j, j ≠ i →
      D.L j (e (h i + s,u)) ≤ h j := by
  obtain ⟨u,hu⟩ := room he hh
  have ht : Tendsto (fun s : ℝ => (h i+s,u)) (𝓝 0) (𝓝 (h i,u)) := by
    simpa using ((tendsto_const_nhds (x := h i)).add (tendsto_id (x := 𝓝 (0 : ℝ)))).prodMk_nhds
      (tendsto_const_nhds (x := u))
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (ht.eventually hu)
  refine ⟨u,r/2,half_pos hr,fun s hs j hj => ?_⟩
  exact (hb (show s ∈ Metric.ball (0:ℝ) r by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]; linarith) j hj).le

end Facet

end AlgebraicLifting.LogConcave
