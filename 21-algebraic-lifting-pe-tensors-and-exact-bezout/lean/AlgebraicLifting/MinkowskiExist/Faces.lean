import AlgebraicLifting.MinkowskiExist.Inward

/-! Every row of the maximizing presentation is a true facet. Saturation of the first variation fixes all areas. -/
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
theorem base_convex (u : ρ → V n) (e : ρ → FacetCoordinates n) (h : ρ → ℝ) (i : ρ) :
    Convex ℝ (base (normals u) e h i) := by
  intro x hx y hy r s hr hs hrs
  change e i (h i,r • x + s • y) ∈ region (normals u) h
  have hid : (h i,r • x + s • y) = r • (h i,x) + s • (h i,y) := by
    refine Prod.ext ?_ rfl
    change h i = r * h i + s * h i
    rw [← add_mul,hrs,one_mul]
  rw [hid,map_add,map_smul,map_smul]
  exact region_convex _ _ hx hy hr hs hrs

omit [Fintype ρ] in
theorem tangent_vanish (he : adapted (normals u) e) {i j : ρ} {y : Fin n → ℝ}
    (hy : y ∈ interior (base (normals u) e h i)) (hj : normals u j (e i (h i,y)) = h j)
    {v : V n} (hv : normals u i v = 0) : normals u j v = 0 := by
  have le (w : V n) (hw : normals u i w = 0) : normals u j w ≤ 0 := by
    obtain ⟨⟨t,z⟩,rfl⟩ := (e i).surjective w
    rw [he i] at hw
    subst t
    have hc : Tendsto (fun t : ℝ => y + t • z) (𝓝[>] 0) (𝓝 y) := by
      simpa using ((show Continuous (fun t : ℝ => y + t • z) by fun_prop).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
    obtain ⟨t,ht,ht'⟩ := ((hc.eventually (mem_interior_iff_mem_nhds.mp hy)).and
      self_mem_nhdsWithin).exists
    have hi := ht j
    have id : (h i,y + t • z) = (h i,y) + t • ((0 : ℝ),z) := by simp [Prod.smul_mk]
    rw [id,map_add,map_smul,map_add,map_smul,hj,smul_eq_mul] at hi
    apply nonpos_of_mul_nonpos_right _ (show 0 < t from ht')
    linarith only [hi]
  have hl := le (-v) (by rw [map_neg,hv,neg_zero])
  rw [map_neg,neg_nonpos] at hl
  exact le_antisymm (le v hv) hl

theorem Data.facet (p : Data u a) (he : adapted (normals u) e) (hh : ∀ i, 0 < h i)
    (i : ρ) (hp : 0 < volume.real (base (normals u) e h i)) :
    ∃ x, normals u i x = h i ∧ ∀ j, j ≠ i → normals u j x < h j := by
  have hc := p.shadow_compact e h i 0
  rw [shadow_zero he] at hc
  obtain ⟨y,hy⟩ := interior_of_volume hc (base_convex _ _ _ _) hp
  refine ⟨_,he i (h i) y,fun j hji => ?_⟩
  apply lt_of_le_of_ne (interior_subset hy j)
  intro hj
  let c := normals u i (u j)
  have hi : normals u i (u j - c • u i) = 0 := by
    rw [map_sub,map_smul,show normals u i (u i) = 1 from p.unit i,smul_eq_mul,mul_one]
    exact sub_self c
  have hz := tangent_vanish he hy hj hi
  have hu : u j = c • u i := by
    apply sub_eq_zero.mp
    apply dotProduct_self_eq_zero.mp
    rw [sub_dotProduct,smul_dotProduct]
    change normals u j _ - c • normals u i _ = 0
    rw [hz,hi,smul_zero,sub_zero]
  have hc' : c * c = 1 := by
    have h1 : u j ⬝ᵥ u j = 1 := p.unit j
    rwa [hu,smul_dotProduct,dotProduct_smul,show u i ⬝ᵥ u i = 1 from p.unit i,
      smul_eq_mul,smul_eq_mul,mul_one] at h1
  have hci : 0 < c := by
    change u j ⬝ᵥ e i (h i,y) = h j at hj
    rw [hu,smul_dotProduct,smul_eq_mul,show u i ⬝ᵥ e i (h i,y) = h i from he i _ _] at hj
    exact pos_of_mul_pos_left (hj.symm ▸ hh j) (hh i).le
  have h1 : c = 1 := by nlinarith only [hc',hci]
  exact hji (p.distinct (by rwa [h1,one_smul] at hu))

theorem Optimum.present (q : Optimum u a h) (p : Data u a) (he : adapted (normals u) e) :
    Irredundant u h := by
  refine ⟨p.compact _,interior_of_positive q.positive,fun i => p.facet he q.positive i ?_⟩
  exact pos_of_mul_pos_right ((mul_pos q.factor_pos (p.pos i)).trans_le (q.face_lower p he i))
    (facetFactor_pos _).le

theorem Optimum.proportional (q : Optimum u a h) (p : Data u a) (he : adapted (normals u) e)
    (i : ρ) : facetFactor (e i) * volume.real (base (normals u) e h i) = factor u h * a i := by
  have pr := (q.present p he).present p.unit
  have upper := Supports.lower he pr q.positive
  rw [variation,term_self pr.body,Fintype.card_fin] at upper
  have H (j : ρ) (_ : j ∈ univ) : h j * (factor u h * a j) ≤
      h j * (facetFactor (e j) * volume.real (base (normals u) e h j)) :=
    mul_le_mul_of_nonneg_left (q.face_lower p he j) (q.positive j).le
  have H' : ∑ j, h j * (factor u h * a j) = factor u h := by
    calc
      _ = factor u h * cost a h := by
        unfold cost
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [q.norm,mul_one]
  exact mul_left_cancel₀ (q.positive i).ne' (((sum_eq_sum_iff_of_le H).mp
    (le_antisymm (sum_le_sum H) (upper.trans_eq H'.symm))) i (mem_univ i)).symm

end AlgebraicLifting.MinkowskiExist
