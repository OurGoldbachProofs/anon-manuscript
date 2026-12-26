import AlgebraicLifting.MinkowskiExist.Faces
import AlgebraicLifting.LogConcave.GridPoly

/-! Prescribing the exact areas by dilation, with uniqueness modulo translations. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.MinkowskiExist
open MeasureTheory Filter Topology Finset MixedVolume AlgebraicLifting.Convex LogConcave
open scoped Pointwise
open Fan Uniqueness Supports
variable {n : ℕ} {ρ : Type} [Fintype ρ] {u : ρ → V n} {a h k : ρ → ℝ}

variable {e : ρ → FacetCoordinates n}

omit [Fintype ρ] in
theorem scale_base (u : ρ → V n) (e : ρ → FacetCoordinates n) (h : ρ → ℝ)
    {t : ℝ} (ht : 0 < t) (i : ρ) :
    base (normals u) e (t • h) i = t • base (normals u) e h i := by
  ext y
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne']
  change e i ((t • h) i,y) ∈ region (normals u) (t • h) ↔
    e i (h i,t⁻¹ • y) ∈ region (normals u) h
  rw [region_scale _ _ ht,Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne',← map_smul]
  simp [Prod.smul_mk,ht.ne']

structure Realizes (u : ρ → V n) (a h : ρ → ℝ) : Prop where
  proper : Irredundant u h
  areas : ∀ i, facetArea (region (normals u) h) (u i) (h i) = a i

theorem Data.realize (p : Data u a) (hn : 0 < n) :
    ∃ h, (∀ i, 0 < h i) ∧ Realizes u a h := by
  obtain ⟨h,q⟩ := p.optimize
  choose e he ht using fun i => normal_coordinates (p.unit i)
  have he' : adapted (normals u) e := he
  let t : ℝ := (factor u h)⁻¹ ^ ((n : ℝ)⁻¹)
  have hs : 0 < t := Real.rpow_pos_of_pos (inv_pos.mpr q.factor_pos) _
  have hpow : t^n = (factor u h)⁻¹ := Real.rpow_inv_natCast_pow
    (inv_pos.mpr q.factor_pos).le hn.ne'
  have hp (i) : 0 < (t • h) i := mul_pos hs (q.positive i)
  have hr : Irredundant u (t • h) := by
    refine ⟨p.compact _,interior_of_positive hp,fun i => ?_⟩
    obtain ⟨x,hx,hj⟩ := (q.present p he').facet i
    exact ⟨t • x,by rw [map_smul,hx]; rfl,fun j hji => by
      rw [map_smul]; exact mul_lt_mul_of_pos_left (hj j hji) hs⟩
  refine ⟨_,hp,hr,fun i => ?_⟩
  rw [area_coordinates he ht (hr.present p.unit)]
  change facetFactor (e i) * volume.real (base (normals u) e (t • h) i) = a i
  rw [scale_base _ _ _ hs,volume_dilate _ hs.le,Fintype.card_fin,hpow,mul_left_comm,
    q.proportional p he',inv_mul_cancel_left₀ q.factor_pos.ne']

theorem Data.unique (p : Data u a) (hn : 0 < n) (hr : Realizes u a h) (hs : Realizes u a k) :
    ∃ v, region (normals u) k = region (normals u) h + {v} :=
  unit_normal_uniqueness hn p.unit hr.proper hs.proper
    (fun i => (hr.areas i).trans (hs.areas i).symm)

theorem Data.poly (p : Data u a) (hh : ∀ i, 0 < h i) :
    FinitePoly (region (normals u) h) := by
  have hf := finite_vertices (normals u) h
  refine ⟨⟨_,hf,?_⟩,region_zero _ hh⟩
  rw [← (hf.isCompact_convexHull ℝ).isClosed.closure_eq]
  exact closure_convexHull_extremePoints (p.compact _) (region_convex _ _)

/-- A finite family of distinct unit vectors spanning the ambient space, with
positive balanced weights, occurs as the complete irredundant half-space
presentation of a polytope, unique up to translation. -/
theorem minkowski_existence (hn : 0 < n) (hu : ∀ i, u i ⬝ᵥ u i = 1)
    (hi : Function.Injective u) (hs : Submodule.span ℝ (Set.range u) = ⊤)
    (ha : ∀ i, 0 < a i) (hb : ∑ i, a i • u i = 0) :
    ∃ h, (∀ i, 0 < h i) ∧ FinitePoly (region (normals u) h) ∧ Realizes u a h ∧
      ∀ k, Realizes u a k → ∃ v, region (normals u) k = region (normals u) h + {v} := by
  have p : Data u a := ⟨hu,hi,hs,ha,hb⟩
  obtain ⟨h,hh,hr⟩ := p.realize hn
  exact ⟨h,hh,p.poly hh,hr,fun _ => p.unique hn hr⟩

end AlgebraicLifting.MinkowskiExist
