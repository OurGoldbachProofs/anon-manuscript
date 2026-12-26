import AlgebraicLifting.LogConcave.FacetCoordinates
import AlgebraicLifting.LogConcave.Slots
import AlgebraicLifting.Uniqueness.Tangency

/-! Finite irredundant half-space descriptions. Each normal uses the same
linear coordinates for both bodies. Equality of areas is unchanged by the
choice of basis on the parallel hyperplanes. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Uniqueness
open MeasureTheory Filter Topology Finset MixedVolume AlgebraicLifting.Convex LogConcave
open scoped Pointwise
namespace Supports
variable {n : ℕ} {ρ : Type} {L : ρ → (Fin (n+1) → ℝ) →ₗ[ℝ] ℝ}
variable {e : ρ → FacetCoordinates n} {h k : ρ → ℝ}

def adapted (L : ρ → (Fin (n+1) → ℝ) →ₗ[ℝ] ℝ) (e : ρ → FacetCoordinates n) :=
  ∀ i t y, L i (e i (t,y)) = t

structure Presentation (L : ρ → (Fin (n+1) → ℝ) →ₗ[ℝ] ℝ) (h : ρ → ℝ) : Prop where
  body : Body (region L h)
  full : 0 < volume.real (region L h)
  inside : ∃ a, ∀ i, L i a < h i
  facets : ∀ i, ∃ x, L i x = h i ∧ ∀ j, j ≠ i → L j x < h j

def base (L : ρ → (Fin (n+1) → ℝ) →ₗ[ℝ] ℝ) (e : ρ → FacetCoordinates n) (h : ρ → ℝ)
    (i : ρ) := {y | e i (h i,y) ∈ region L h}

theorem compact_base (he : adapted L e) (p : Presentation L h) (i : ρ) :
    IsCompact (base L e h i) := by
  have eq : base L e h i =
      (fun x => ((e i).symm x).2) '' (region L h ∩ {x | L i x = h i}) := by
    ext y
    constructor
    · intro hy
      exact ⟨_,⟨hy,he i _ _⟩,by simp⟩
    rintro ⟨x,⟨hx,hi⟩,rfl⟩
    have eh := he i ((e i).symm x).1 ((e i).symm x).2
    rw [Prod.mk.eta,LinearEquiv.apply_symm_apply] at eh
    change e i (h i,_) ∈ region L h
    rw [← show L i x = h i from hi,eh,Prod.mk.eta,LinearEquiv.apply_symm_apply]
    exact hx
  rw [eq]
  exact (p.body.compact.inter_right
    (isClosed_eq (L i).continuous_of_finiteDimensional continuous_const)).image
      ((e i).symm.toLinearMap.continuous_of_finiteDimensional.snd)

def shift (L : ρ → (Fin (n+1) → ℝ) →ₗ[ℝ] ℝ) (h : ρ → ℝ) (a : Fin (n+1) → ℝ) :=
  fun i => h i - L i a

theorem shift_mem {a x : Fin (n+1) → ℝ} :
    x ∈ region L (shift L h a) ↔ x + a ∈ region L h := by
  simp only [LogConcave.region,Set.mem_ofPred_eq,shift,map_add,le_sub_iff_add_le]

theorem shift_region (L : ρ → (Fin (n+1) → ℝ) →ₗ[ℝ] ℝ) (h : ρ → ℝ) (a : Fin (n+1) → ℝ) :
    region L (shift L h a) = {-a} + region L h := by
  ext x
  rw [shift_mem]
  constructor
  · intro hx
    exact ⟨_,rfl,_,hx,by dsimp only; rw [add_left_comm,neg_add_cancel,add_zero]⟩
  rintro ⟨_,rfl,y,hy,rfl⟩
  rwa [show -a + y + a = y by rw [add_right_comm,neg_add_cancel,zero_add]]

theorem shift_area (he : adapted L e) (h : ρ → ℝ) (a : Fin (n+1) → ℝ) (i : ρ) :
    volume.real (base L e (shift L h a) i) = volume.real (base L e h i) := by
  let y := ((e i).symm a).2
  have hi : e i (L i a,y) = a := by
    have eh := he i ((e i).symm a).1 y
    dsimp only [y] at *
    rw [Prod.mk.eta,LinearEquiv.apply_symm_apply] at eh
    rw [eh,Prod.mk.eta,LinearEquiv.apply_symm_apply]
  suffices base L e (shift L h a) i = {-y} + base L e h i by rw [this,translate_volume]
  ext x
  have hh : e i (shift L h a i,x) + a = e i (h i,x+y) := by
    calc
      _ = e i (shift L h a i,x) + e i (L i a,y) := by rw [hi]
      _ = _ := by rw [← map_add,Prod.mk_add_mk,shift,sub_add_cancel]
  rw [base,Set.mem_ofPred_eq,shift_mem,hh]
  constructor
  · intro hx
    exact ⟨-y,rfl,x+y,hx,by dsimp only; rw [add_left_comm,neg_add_cancel,add_zero]⟩
  rintro ⟨_,rfl,z,hz,rfl⟩
  rw [show -y + z + y = z by rw [add_right_comm,neg_add_cancel,zero_add]]
  exact hz

theorem recentre (p : Presentation L h) (a : Fin (n+1) → ℝ) :
    Presentation L (shift L h a) := by
  have pp := p.body
  constructor
  · rw [shift_region]
    exact Body.add ⟨isCompact_singleton,convex_singleton _,Set.singleton_nonempty _⟩ pp
  · rw [shift_region,translate_volume]
    exact p.full
  · obtain ⟨x,hx⟩ := p.inside
    exact ⟨x-a,fun i => by rw [map_sub]; unfold shift; linarith only [hx i]⟩
  intro i
  obtain ⟨x,hx,hj⟩ := p.facets i
  exact ⟨x-a,by rw [map_sub,hx]; rfl, fun j hji => by
    rw [map_sub]; unfold shift; linarith only [hj j hji]⟩

/-- A uniform inward margin, also when the supporting plane is moved
a short distance in either direction. -/
theorem margin [Fintype ρ] (he : adapted L e) (p : Presentation L h) (k : ρ → ℝ) :
    ∃ u : ρ → Fin n → ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Set.Icc 0 δ, ∀ i j, j ≠ i →
      L j (e i (h i + s*k i,u i)) ≤ h j ∧
      L j (e i (h i - s*k i,u i)) + δ*k j ≤ h j := by
  choose x h₁ h₂ using p.facets
  let u := fun i => ((e i).symm (x i)).2
  have eh (i) : e i (h i,u i) = x i := by
    have h' := he i ((e i).symm (x i)).1 (u i)
    dsimp only [u] at *
    rw [Prod.mk.eta,LinearEquiv.apply_symm_apply,h₁] at h'
    rw [h',Prod.mk.eta,LinearEquiv.apply_symm_apply]
  have hδ : ∀ᶠ t : ℝ × ℝ in 𝓝 0, ∀ i j, j ≠ i →
      L j (e i (h i + t.1*k i,u i)) + t.2*k j ≤ h j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : j = i
    · exact Eventually.of_forall fun _ hne => (hne hij).elim
    have hc := (L j).continuous_of_finiteDimensional.comp
      (e i).toLinearMap.continuous_of_finiteDimensional
    have hb : Continuous (fun t : ℝ × ℝ => L j (e i (h i + t.1*k i,u i)) + t.2*k j) :=
      (hc.comp (by fun_prop)).add (by fun_prop)
    filter_upwards [hb.continuousAt.eventually (gt_mem_nhds (by simpa [eh] using h₂ i j hij :
      L j (e i (h i + (0 : ℝ × ℝ).1*k i,u i)) + (0 : ℝ × ℝ).2*k j < h j))] with t ht
    exact fun _ => le_of_lt ht
  obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.mp hδ
  refine ⟨u,d/2,half_pos hd,fun s hs i j hij => ?_⟩
  have hm (a b : ℝ) (ha : |a| ≤ d/2) (hb : |b| ≤ d/2) :=
    hball (show (a,b) ∈ Metric.ball (0 : ℝ × ℝ) d by
      rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff,Real.norm_eq_abs,Real.norm_eq_abs]
      constructor <;> linarith) i j hij
  constructor
  · simpa using hm s 0 (by rw [abs_of_nonneg hs.1]; exact hs.2) (by rw [abs_zero]; positivity)
  simpa [sub_eq_add_neg] using hm (-s) (d/2)
    (by rw [abs_neg,abs_of_nonneg hs.1]; exact hs.2) (by rw [abs_of_pos (half_pos hd)])

end Supports
end AlgebraicLifting.Uniqueness
