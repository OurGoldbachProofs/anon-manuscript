import AlgebraicLifting.MinkowskiExist.Optimizer
import AlgebraicLifting.LogConcave.FacetPrisms

/-! An inward variation estimates each projected face before any irredundancy assumption. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.MinkowskiExist
open MeasureTheory Filter Topology Finset MixedVolume AlgebraicLifting.Convex LogConcave
open scoped Pointwise
open Fan Uniqueness Supports
variable {n : ℕ} {ρ : Type} [Fintype ρ] {u : ρ → V n} {a h k : ρ → ℝ}

open Facet
variable {e : ρ → FacetCoordinates n}

def strip (u : ρ → V n) (h : ρ → ℝ) (i : ρ) (t : ℝ) :=
  region (normals u) h ∩ {x | h i - t ≤ normals u i x}

def shadow (u : ρ → V n) (e : ρ → FacetCoordinates n) (h : ρ → ℝ) (i : ρ) (t : ℝ) :=
  (fun x => ((e i).symm x).2) '' strip u h i t

theorem Data.shadow_compact (p : Data u a) (e : ρ → FacetCoordinates n) (h : ρ → ℝ)
    (i : ρ) (t : ℝ) : IsCompact (shadow u e h i t) :=
  ((p.compact h).inter_right (isClosed_le continuous_const
    (normals u i).continuous_of_finiteDimensional)).image
      (e i).symm.toLinearMap.continuous_of_finiteDimensional.snd

theorem Data.shadow_upper (p : Data u a) (e : ρ → FacetCoordinates n) (h : ρ → ℝ)
    (i : ρ) : UpperSemicontinuousOn (fun t => volume.real (shadow u e h i t)) Set.univ := by
  have hc : IsClosed {z : ℝ × V n | z.2 ∈ strip u h i z.1} :=
    ((region_closed _ _).preimage continuous_snd).inter
      (isClosed_le (continuous_const.sub continuous_fst)
        ((normals u i).continuous_of_finiteDimensional.comp continuous_snd))
  exact projected_upper (p.compact h) (strip u h i) hc (fun _ _ => Set.inter_subset_left)
    _ (e i).symm.toLinearMap.continuous_of_finiteDimensional.snd

omit [Fintype ρ] in
theorem shadow_zero (he : adapted (normals u) e) (h : ρ → ℝ) (i : ρ) :
    shadow u e h i 0 = base (normals u) e h i := by
  ext y
  constructor
  · rintro ⟨x,⟨hx,hi⟩,rfl⟩
    change h i - 0 ≤ normals u i x at hi
    rw [sub_zero] at hi
    obtain ⟨⟨z,y⟩,rfl⟩ := (e i).surjective x
    have hz := (he i z y).symm.trans (le_antisymm (hx i) hi)
    subst z
    change e i (h i,((e i).symm (e i (h i,y))).2) ∈ region (normals u) h
    rw [LinearEquiv.symm_apply_apply]
    exact hx
  intro hy
  exact ⟨_,⟨hy,by change h i - 0 ≤ normals u i (e i (h i,y)); rw [sub_zero,he i]⟩,by simp⟩

theorem Data.lost_volume [DecidableEq ρ] (p : Data u a) (he : adapted (normals u) e)
    (h : ρ → ℝ) (i : ρ) {t : ℝ} (ht : 0 < t) :
    vol u h - vol u (move h i (-t)) ≤ t * (facetFactor (e i) * volume.real (shadow u e h i t)) := by
  have hs : region (normals u) (move h i (-t)) ⊆ region (normals u) h := by
    intro x hx j
    by_cases hj : j = i
    · subst j
      have h' := hx i
      rw [move_self] at h'
      linarith only [h',ht]
    exact (hx j).trans_eq (move_other hj _ _)
  obtain ⟨hm,hf⟩ := prism_volume (e i) (h i-t) ht.le (p.shadow_compact e h i t)
  unfold vol
  rw [← measureReal_sdiff hs (p.compact _).measurableSet (p.compact _).measure_ne_top,← hm]
  apply measureReal_mono _ hf
  rintro x ⟨hx,hn⟩
  have hlo : h i - t < normals u i x := by
    by_contra! hle
    apply hn
    intro j
    by_cases hj : j = i
    · subst j; rw [move_self]; exact hle
    rw [move_other hj]
    exact hx j
  refine ⟨?_,⟨x,⟨hx,hlo.le⟩,rfl⟩⟩
  have heq := he i ((e i).symm x).1 ((e i).symm x).2
  rw [Prod.mk.eta,LinearEquiv.apply_symm_apply] at heq
  rw [← heq,sub_add_cancel]
  exact ⟨hlo,hx i⟩

theorem loss_limit (d : ℕ) (v b : ℝ) :
    Tendsto (fun t : ℝ => (v - (1-t*b)^d * v) / t) (𝓝[>] 0) (𝓝 (d * v * b)) := by
  have hd := (((((hasDerivAt_id' (0 : ℝ)).mul_const b).const_sub 1).pow d).mul_const v).const_sub v
  simpa [Pi.pow_apply,div_eq_inv_mul,mul_comm b v,mul_assoc] using hd.tendsto_slope_zero_right

def factor (u : ρ → V n) (h : ρ → ℝ) := ((n+1 : ℕ) : ℝ) * vol u h

theorem Optimum.factor_pos (q : Optimum u a h) : 0 < factor u h :=
  mul_pos (by positivity) q.full

theorem Optimum.face_lower (q : Optimum u a h) (p : Data u a) (he : adapted (normals u) e)
    (i : ρ) : factor u h * a i ≤ facetFactor (e i) * volume.real (base (normals u) e h i) := by
  classical
  rw [← shadow_zero he]
  by_contra! hl
  obtain ⟨b,hb,hb'⟩ := exists_between hl
  have hh := p.shadow_upper e h i 0 (Set.mem_univ _) _
    ((lt_div_iff₀' (facetFactor_pos (e i))).mpr hb)
  rw [nhdsWithin_univ] at hh
  have hd := (loss_limit (n+1) (vol u h) (a i)).eventually_const_lt hb'
  have hc : ∀ᶠ t : ℝ in 𝓝 0, 0 < 1 - t * a i :=
    (show Continuous (fun t : ℝ => 1 - t * a i) by fun_prop).continuousAt.eventually
      (lt_mem_nhds (by simp : 0 < 1 - 0 * a i))
  have hm : ∀ᶠ t : ℝ in 𝓝 0, t < h i := gt_mem_nhds (q.positive i)
  obtain ⟨t,ht,htd,hth,htc,htm⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
    (hd.and ((hh.and (hc.and hm)).filter_mono nhdsWithin_le_nhds))).exists
  have ht' : 0 < t := ht
  have hk : 0 ≤ move h i (-t) := by
    intro j
    by_cases hj : j = i
    · subst j
      rw [move_self,← sub_eq_add_neg]
      exact (sub_pos.mpr htm).le
    rw [move_other hj]
    exact (q.positive j).le
  have hk' : cost a (move h i (-t)) = 1 - t * a i := by
    rw [← q.norm]
    simp [move,cost,Pi.single_apply,mul_add,sum_add_distrib,mul_ite,mul_comm,sub_eq_add_neg]
  have H := q.bound hk (hk'.symm ▸ htc)
  rw [hk'] at H
  exact htd.not_ge ((div_le_iff₀' ht').mpr
    (((sub_le_sub_left H (vol u h)).trans (p.lost_volume he h i ht')).trans
      (mul_le_mul_of_nonneg_left ((lt_div_iff₀' (facetFactor_pos (e i))).mp hth).le ht'.le)))

end AlgebraicLifting.MinkowskiExist
