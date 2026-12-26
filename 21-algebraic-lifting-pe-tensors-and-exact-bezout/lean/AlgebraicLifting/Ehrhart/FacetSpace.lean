import AlgebraicLifting.Ehrhart.Simplex

/-! The full lattice parallel to a facet, with its Euclidean measure.
The lattice is the intersection with the ambient integer grid; in particular
it need not be generated over the integers by the edges. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Ehrhart
open Finset Filter Topology
open scoped Pointwise

open MixedVolume Module MeasureTheory

variable {ι β : Type} [Fintype ι] [Fintype β]

def standardGrid (ι : Type) [Fintype ι] :=
  Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))

theorem mem_standardGrid (x : ι → ℝ) : x ∈ standardGrid ι ↔ ∃ z : ι → ℤ, embedZ z = x := by
  rw [standardGrid,Basis.mem_span_iff_repr_mem]
  simp only [Pi.basisFun_repr]
  constructor
  · intro h
    choose z hz using h
    exact ⟨z,funext hz⟩
  rintro ⟨z,rfl⟩ i
  exact ⟨z i,rfl⟩

namespace Frame

variable (F : Frame β ι) (i : β)

def normal : Dual ℝ (EuclideanSpace ℝ ι) :=
  (LinearMap.proj i).comp <| F.coord.toLinearMap.comp <|
    (LinearMap.inr ℝ ℝ (ι → ℝ)).comp (EuclideanSpace.equiv ι ℝ).toLinearMap

/-- The Euclidean vector space parallel to the opposite facet. -/
def tangent : Submodule ℝ (EuclideanSpace ℝ ι) := (F.normal i).ker

def project : F.tangent i →ₗ[ℝ] (ι → ℝ) :=
  (EuclideanSpace.equiv ι ℝ).toLinearMap.comp (F.tangent i).subtype

omit [Fintype ι] in
theorem project_inj : Function.Injective (F.project i) :=
  (EuclideanSpace.equiv ι ℝ).injective.comp Subtype.val_injective

omit [Fintype ι] in
theorem project_zero (x : F.tangent i) : F.coord (0,F.project i x) i = 0 := x.property

def lattice := ZLattice.comap ℝ (standardGrid ι) (F.project i)

instance : DiscreteTopology (F.lattice i) := by
  let _ : DiscreteTopology (standardGrid ι) := by unfold standardGrid; infer_instance
  exact ZLattice.comap_discreteTopology _ _ (F.project i).continuous_of_finiteDimensional
    (F.project_inj i)

theorem lattice_mem (x : F.tangent i) :
    x ∈ F.lattice i ↔ ∃ z : ι → ℤ, embedZ z = F.project i x :=
  mem_standardGrid _

omit [Fintype ι] in
theorem vertex [DecidableEq β] (j : β) :
    F.coord (1,embedZ (F.vertices j)) = Pi.single j 1 := by
  apply F.coord.symm.injective
  rw [F.coord.symm_apply_apply,F.inverse]
  ext k <;> simp [liftMap,Pi.single_apply,ite_smul]

omit [Fintype ι] in
theorem difference [DecidableEq β] (j k : β) :
    F.coord (0,embedZ (F.vertices j) - embedZ (F.vertices k)) =
    Pi.single j 1 - Pi.single k 1 := by
  rw [← F.vertex j,← F.vertex k,← map_sub]
  simp

variable [Nontrivial β]

theorem tangent_rank : finrank ℝ (F.tangent i) = Fintype.card ι - 1 := by
  classical
  obtain ⟨j,hj⟩ := exists_ne i
  have hn : F.normal i ≠ 0 := by
    intro he
    have h := LinearMap.congr_fun he ((EuclideanSpace.equiv ι ℝ).symm
      (embedZ (F.vertices i) - embedZ (F.vertices j)))
    change F.coord (0,(EuclideanSpace.equiv ι ℝ) ((EuclideanSpace.equiv ι ℝ).symm
      (embedZ (F.vertices i) - embedZ (F.vertices j)))) i = 0 at h
    rw [ContinuousLinearEquiv.apply_symm_apply,F.difference] at h
    simp [Ne.symm hj] at h
  have hh := Module.Dual.finrank_ker_add_one_of_ne_zero hn
  rw [finrank_euclideanSpace] at hh
  unfold tangent
  omega

omit [Nontrivial β] in
theorem edge_mem (j k : β) (hj : j ≠ i) (hk : k ≠ i) :
    ∃ x ∈ F.lattice i, F.project i x = embedZ (F.vertices j) - embedZ (F.vertices k) := by
  classical
  let z := embedZ (F.vertices j) - embedZ (F.vertices k)
  let x : F.tangent i := ⟨(EuclideanSpace.equiv ι ℝ).symm z,by
    change F.coord (0,(EuclideanSpace.equiv ι ℝ) ((EuclideanSpace.equiv ι ℝ).symm z)) i = 0
    rw [ContinuousLinearEquiv.apply_symm_apply]
    simp [z,F.difference,Ne.symm hj,Ne.symm hk]⟩
  have he : F.project i x = z := (EuclideanSpace.equiv ι ℝ).apply_symm_apply z
  refine ⟨x,(F.lattice_mem i x).mpr ⟨F.vertices j - F.vertices k,?_⟩,he⟩
  rw [he]
  ext
  simp [z,embedGrid]

instance fullLattice : IsZLattice ℝ (F.lattice i) where
  span_top := by
    classical
    obtain ⟨j,hj⟩ := exists_ne i
    have h (k : β) : ∃ y ∈ F.lattice i, k ≠ i →
        F.project i y = embedZ (F.vertices k) - embedZ (F.vertices j) := by
      by_cases hk : k = i
      · exact ⟨0,Submodule.zero_mem _,fun h => (h hk).elim⟩
      obtain ⟨y,hy,he⟩ := F.edge_mem i k j hk hj
      exact ⟨y,hy,fun _ => he⟩
    choose y hy he using h
    apply Submodule.eq_top_iff'.mpr
    intro x
    let z := F.coord (0,F.project i x)
    have hz : ∑ k, z k = 0 := F.height _
    have hv : ∑ k, z k • embedZ (F.vertices k) = F.project i x :=
      congrArg Prod.snd ((F.inverse z).symm.trans (F.coord.symm_apply_apply _))
    have hs : ∑ k, z k • y k = x := by
      apply F.project_inj i
      rw [map_sum]
      have hw (k : β) : F.project i (z k • y k) =
          z k • (embedZ (F.vertices k) - embedZ (F.vertices j)) := by
        by_cases hk : k = i
        · rw [hk,show z i = 0 from F.project_zero i x,zero_smul,zero_smul,map_zero]
        rw [map_smul,he _ hk]
      simp_rw [hw,smul_sub,sum_sub_distrib,hv,← sum_smul,hz,zero_smul,sub_zero]
    rw [← hs]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
      (Submodule.subset_span (hy k))

def base := Classical.choose (exists_ne i)

omit [Fintype β] in
theorem base_ne : base i ≠ i := Classical.choose_spec (exists_ne i)

def pinned (x : F.tangent i) : ι → ℝ := embedZ (F.vertices (base i)) + F.project i x

/-- The facet through all vertices except vertex i, translated into its own
Euclidean vector space by one of its vertices. -/
def facet := F.pinned i ⁻¹' F.simplex

theorem facet_compact : IsCompact (F.facet i) := by
  have he : IsClosedEmbedding (F.pinned i) :=
    (Homeomorph.addLeft _).isClosedEmbedding.comp
      (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr (F.project_inj i)))
  exact he.isCompact_preimage F.compact

omit [Fintype ι] in
theorem facet_convex : Convex ℝ (F.facet i) := by
  intro x hx y hy a b ha hb hab
  change F.pinned i (a • x + b • y) ∈ F.simplex
  have he : F.pinned i (a • x + b • y) = a • F.pinned i x + b • F.pinned i y := by
    simp only [pinned,map_add,map_smul,smul_add,add_add_add_comm (a • embedZ _) _ (b • embedZ _),
      ← add_smul,hab,one_smul]
  rw [he]
  exact F.simplex_convex hx hy ha hb hab

omit [Fintype ι] in
theorem pinned_zero (x : F.tangent i) : F.coord (1,F.pinned i x) i = 0 := by
  classical
  have e : ((1 : ℝ),F.pinned i x) =
      (1,embedZ (F.vertices (base i))) + ((0 : ℝ),F.project i x) :=
    Prod.ext (add_zero _).symm rfl
  rw [e,map_add,F.vertex,Pi.add_apply,F.project_zero i x]
  simp [Ne.symm (base_ne i)]

omit [Fintype ι] in
theorem pinned_range (x : ι → ℝ) (hx : F.coord (1,x) i = 0) :
    ∃ y : F.tangent i, F.pinned i y = x := by
  classical
  let b := embedZ (F.vertices (base i))
  let y := (EuclideanSpace.equiv ι ℝ).symm (x - b)
  have hy : y ∈ F.tangent i := by
    change F.coord (0,(EuclideanSpace.equiv ι ℝ) y) i = 0
    rw [show (EuclideanSpace.equiv ι ℝ) y = x-b from ContinuousLinearEquiv.apply_symm_apply _ _,
      show ((0 : ℝ),x-b) = (1,x) - ((1 : ℝ),b) by simp,map_sub,Pi.sub_apply,hx]
    simp [b,F.vertex,Ne.symm (base_ne i)]
  refine ⟨⟨y,hy⟩,?_⟩
  change b + (EuclideanSpace.equiv ι ℝ) y = x
  rw [show (EuclideanSpace.equiv ι ℝ) y = x-b from ContinuousLinearEquiv.apply_symm_apply _ _,
    add_sub_cancel]

theorem pinned_pos {x : F.tangent i} (hx : x ∈ interior (F.facet i)) {k : β} (hk : k ≠ i) :
    0 < F.coord (1,F.pinned i x) k := by
  classical
  obtain ⟨y,hy⟩ := F.pinned_range i (embedZ (F.vertices k)) (by simp [F.vertex,Ne.symm hk])
  have hc : Tendsto (fun r : ℝ => x + r • (x-y)) (𝓝[>] 0) (𝓝 x) := by
    simpa using ((show Continuous (fun r : ℝ => x + r • (x-y)) by fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨r,hr,hp⟩ := ((hc.eventually (mem_interior_iff_mem_nhds.mp hx)).and
    self_mem_nhdsWithin).exists
  have hh := (F.simplex_mem _).mp hr k
  have he : ((1 : ℝ),F.pinned i (x + r • (x-y))) =
      (1,F.pinned i x) + r • (((1 : ℝ),F.pinned i x) - (1,F.pinned i y)) := by
    apply Prod.ext
    · simp
    simp [pinned,add_assoc]
  change 0 ≤ F.coord (1,F.pinned i (x + r • (x-y))) k at hh
  rw [he,hy,map_add,map_smul,map_sub,F.vertex,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,
    Pi.single_eq_same,smul_eq_mul] at hh
  by_contra! hh'
  have hpr : 0 < r := hp
  nlinarith

def normalizedArea : ℝ := volume.real (F.facet i) / ZLattice.covolume (F.lattice i)

end Frame

end AlgebraicLifting.Ehrhart
