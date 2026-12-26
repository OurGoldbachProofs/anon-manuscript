import AlgebraicLifting.Uniqueness.Minkowski
import AlgebraicLifting.LogConcave.FanPolar

/-! A formulation using Euclidean unit normals. Area is the volume of the
right prism of height one. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Uniqueness
open MeasureTheory Filter Topology Finset MixedVolume AlgebraicLifting.Convex LogConcave
open scoped Pointwise
open Supports Fan
variable {n : ℕ} {ρ : Type} {h k : ρ → ℝ} {u : ρ → V n}

def facetArea (P : Set (V n)) (w : V n) (c : ℝ) : ℝ :=
  volume.real ((P ∩ {x | dot w x = c}) + (fun t : ℝ => t • w) '' Set.Ioc 0 1)

theorem normal_coordinates {w : V n} (hw : dot w w = 1) :
    ∃ e : FacetCoordinates n, (∀ t y, dot w (e (t,y)) = t) ∧ ∀ t : ℝ, e (t,0) = t • w := by
  obtain ⟨b,hb⟩ := exists_facetCoordinates (dot w) (by
    intro hz; rw [hz,LinearMap.zero_apply] at hw; exact zero_ne_one hw)
  let f := (LinearMap.toSpanSingleton ℝ _ w).coprod
    (b.toLinearMap.comp (LinearMap.inr ℝ ℝ (Fin n → ℝ)))
  have hf (t : ℝ) (y : Fin n → ℝ) : f (t,y) = t • w + b (0,y) := rfl
  have he (t y) : dot w (f (t,y)) = t := by
    rw [hf,map_add,map_smul,hw,hb,smul_eq_mul,mul_one,add_zero]
  have hi : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨t,y⟩ h
    have ht : t = 0 := by rw [← he t y,h,map_zero]
    subst t
    rw [hf,zero_smul,zero_add] at h
    exact b.injective (h.trans (map_zero b).symm)
  refine ⟨LinearEquiv.ofBijective f
    ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank b.finrank_eq).mp hi⟩,he,fun t => ?_⟩
  exact (hf t 0).trans (by rw [show ((0:ℝ),(0 : Fin n → ℝ)) = 0 from rfl,map_zero,add_zero])

theorem area_coordinates {e : ρ → FacetCoordinates n} (he : adapted (fun i => dot (u i)) e)
    (ht : ∀ i (t : ℝ), e i (t,0) = t • u i) (p : Presentation (fun i => dot (u i)) h) (i : ρ) :
    facetArea (region (fun j => dot (u j)) h) (u i) (h i) =
      facetFactor (e i) * volume.real (base (fun j => dot (u j)) e h i) := by
  let L := fun j => dot (u j)
  have eq : (region L h ∩ {x | dot (u i) x = h i}) +
      (fun t : ℝ => t • u i) '' Set.Ioc 0 1 = prism (e i) (h i) 1 (base L e h i) := by
    ext x
    constructor
    · rintro ⟨z,⟨hz,hz'⟩,_,⟨t,ht',rfl⟩,rfl⟩
      obtain ⟨⟨c,y⟩,rfl⟩ := (e i).surjective z
      have hc : c = h i := (he i c y).symm.trans hz'
      subst c
      change e i (h i,y) + t • u i ∈ _
      rw [← ht,← map_add,Prod.mk_add_mk,add_zero,prism,Set.mem_preimage,LinearEquiv.symm_apply_apply]
      exact ⟨⟨lt_add_of_pos_right _ ht'.1,add_le_add le_rfl ht'.2⟩,hz⟩
    obtain ⟨⟨c,y⟩,rfl⟩ := (e i).surjective x
    rw [prism,Set.mem_preimage,LinearEquiv.symm_apply_apply]
    rintro ⟨⟨hl,hr⟩,hy⟩
    refine Set.mem_add.mpr ⟨e i (h i,y),⟨hy,he i _ _⟩,_,⟨c-h i,⟨sub_pos.mpr hl,
      sub_le_iff_le_add'.mpr hr⟩,rfl⟩,?_⟩
    dsimp only
    rw [← ht,← map_add,Prod.mk_add_mk,add_zero,add_sub_cancel]
  unfold facetArea
  rw [eq,(prism_volume _ _ zero_le_one (compact_base he p i)).1,one_mul]

/-- A bounded full-dimensional intersection with a genuine facet in every row. -/
structure Irredundant (u : ρ → V n) (h : ρ → ℝ) : Prop where
  bounded : IsCompact (region (fun i => dot (u i)) h)
  full : (interior (region (fun i => dot (u i)) h)).Nonempty
  facet : ∀ i, ∃ x, dot (u i) x = h i ∧ ∀ j, j ≠ i → dot (u j) x < h j

theorem Irredundant.present (p : Irredundant u h) (hu : ∀ i, dot (u i) (u i) = 1) :
    Presentation (fun i => dot (u i)) h := by
  refine ⟨⟨p.bounded,region_convex _ _,p.full.mono interior_subset⟩,
    ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior _ p.full).ne' p.bounded.measure_ne_top,
    ?_,p.facet⟩
  obtain ⟨x,hx⟩ := p.full
  refine ⟨x,fun i => ?_⟩
  have hc : Tendsto (fun t : ℝ => x + t • u i) (𝓝[>] 0) (𝓝 x) := by
    simpa using ((show Continuous (fun t : ℝ => x + t • u i) by fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨t,ht,ht'⟩ := ((hc.eventually (mem_interior_iff_mem_nhds.mp hx)).and
    self_mem_nhdsWithin).exists
  have hi := ht i
  rw [map_add,map_smul,hu,smul_eq_mul,mul_one] at hi
  exact lt_of_lt_of_le (lt_add_of_pos_right _ ht') hi

theorem unit_normal_uniqueness [Fintype ρ] (hn : 0 < n)
    (hu : ∀ i, u i ⬝ᵥ u i = 1) (p : Irredundant u h) (q : Irredundant u k)
    (ha : ∀ i, facetArea (region (fun j => dot (u j)) h) (u i) (h i) =
      facetArea (region (fun j => dot (u j)) k) (u i) (k i)) :
    ∃ v, region (fun j => dot (u j)) k = region (fun j => dot (u j)) h + {v} := by
  choose e he ht using fun i => normal_coordinates (w := u i) (hu i)
  apply minkowski_uniqueness hn (e := e) he (p.present hu) (q.present hu)
  intro i
  have eq := ha i
  rw [area_coordinates (e := e) he ht (p.present hu),area_coordinates (e := e) he ht (q.present hu)] at eq
  exact mul_left_cancel₀ (facetFactor_pos _).ne' eq

end AlgebraicLifting.Uniqueness
