import AlgebraicLifting.Ehrhart.SecondCoefficient
import AlgebraicLifting.Ehrhart.Series
import AlgebraicLifting.Convex.Zonotope

/-! Access from affinely independent vertices and conventional lattice bodies. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Ehrhart
open Finset Filter Topology
open scoped Pointwise

open MixedVolume Polynomial MeasureTheory

variable {ι β : Type} [Fintype ι]

/-- The vertices are arbitrary lattice columns.  No restriction on their determinant. -/
def ofAffine [Fintype β] (v : β → ι → ℤ) (hi : AffineIndependent ℝ (embedZ ∘ v))
    (hc : Fintype.card β = Fintype.card ι + 1) : Frame β ι := by
  let A := liftMap (embedZ ∘ v)
  have hinj : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    have hs : ∑ j, z j = 0 := congrArg Prod.fst hz
    have hv : (univ.weightedVSub (embedZ ∘ v)) z = 0 := by
      rw [weightedVSub_eq_linear_combination _ hs]
      exact congrArg Prod.snd hz
    exact funext fun j => hi univ z hs hv j (mem_univ _)
  have hd : Module.finrank ℝ (β → ℝ) = Module.finrank ℝ (Space ι) := by
    rw [Module.finrank_pi,Module.finrank_prod,Module.finrank_self,Module.finrank_pi,hc,Nat.add_comm]
  have hb : Function.Bijective A :=
    ⟨hinj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hinj⟩
  exact ⟨v,(LinearEquiv.ofBijective A hb).symm,fun _ => rfl⟩

theorem simplex_ehrhart [Fintype β] [Nontrivial β] (v : β → ι → ℤ)
    (hi : AffineIndependent ℝ (embedZ ∘ v)) (hc : Fintype.card β = Fintype.card ι + 1) :
    let F := ofAffine v hi hc
    let p := F.poly (fun _ => 1)
    IsEhrhart (convexHull ℝ (Set.range (embedZ ∘ v))) p ∧
      p.coeff (Fintype.card ι - 1) = (1 / 2 : ℝ) *
        ∑ i, volume.real (F.facet i) / ZLattice.covolume (F.lattice i) :=
  ⟨(ofAffine v hi hc).simplex_ehrhart,
    (ofAffine v hi hc).second_coefficient (ofAffine v hi hc).simplex_ehrhart⟩

theorem IsEhrhart.unique {S : Set (ι → ℝ)} {p q : ℝ[X]}
    (hp : IsEhrhart S p) (hq : IsEhrhart S q) : p = q := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono
  rintro _ ⟨n,rfl⟩
  exact (hp.2.2.2.1 n).trans (hq.2.2.2.1 n).symm

def IntegralHull (S : Set (ι → ℝ)) : Prop :=
  ∃ V : Set (ι → ℤ), V.Finite ∧ S = convexHull ℝ (embedZ '' V)

theorem IntegralHull.ehrhart {S : Set (ι → ℝ)} (h : IntegralHull S)
    (hi : (interior S).Nonempty) : ∃ p : ℝ[X], IsEhrhart S p := by
  obtain ⟨V,hf,rfl⟩ := h
  have he := hf.coe_toFinset
  rw [← he] at hi ⊢
  exact AlgebraicLifting.Ehrhart.ehrhart _ hi

omit [Fintype ι] in
theorem IntegralHull.add {S T : Set (ι → ℝ)} (hs : IntegralHull S) (ht : IntegralHull T) :
    IntegralHull (S + T) := by
  obtain ⟨V,hv,rfl⟩ := hs
  obtain ⟨U,hu,rfl⟩ := ht
  let f : (ι → ℤ) →+ (ι → ℝ) :=
    ⟨⟨embedZ,by ext; simp [embedGrid]⟩,by intros; ext; simp [embedGrid]⟩
  refine ⟨V+U,hv.add hu,?_⟩
  rw [show embedZ '' (V+U) = _ from Set.image_add f, convexHull_add]
  rfl

omit [Fintype ι] in
theorem integralZonotope [Fintype β] (v : β → ι → ℤ) :
    IntegralHull (Convex.zonotope (embedZ ∘ v)) := by
  classical
  have h (s : Finset β) : IntegralHull (∑ i ∈ s, segment ℝ 0 (embedZ (v i))) := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨{0},Set.finite_singleton _,by
        simp [show embedZ (0 : ι → ℤ) = 0 by ext; simp [embedGrid],Set.singleton_zero]⟩
    | @insert i s hi ih =>
      rw [sum_insert hi]
      refine IntegralHull.add ⟨{0,v i},Set.finite_singleton _ |>.insert _,?_⟩ ih
      simp [show embedZ (0 : ι → ℤ) = 0 by ext; simp [embedGrid],convexHull_pair]
  exact h univ

theorem zonotope_ehrhart [Fintype β] (v : β → ι → ℤ)
    (h : (interior (Convex.zonotope (embedZ ∘ v))).Nonempty) :
    ∃ p : ℝ[X], IsEhrhart (Convex.zonotope (embedZ ∘ v)) p :=
  (integralZonotope v).ehrhart h

/-- Cross-polytopes with integral center and arbitrary lattice directions. -/
def cross (b : ι → ℤ) (v : ι → ι → ℤ) :=
  convexHull ℝ (Set.range (fun i => embedZ (b + v i)) ∪ Set.range (fun i => embedZ (b - v i)))

theorem cross_ehrhart (b : ι → ℤ) (v : ι → ι → ℤ) (h : (interior (cross b v)).Nonempty) :
    ∃ p : ℝ[X], IsEhrhart (cross b v) p := by
  apply IntegralHull.ehrhart _ h
  refine ⟨Set.range (fun i => b + v i) ∪ Set.range (fun i => b - v i),
    (Set.finite_range _).union (Set.finite_range _),?_⟩
  rw [Set.image_union,← Set.range_comp,← Set.range_comp]
  rfl

theorem box_ehrhart (a b : ι → ℤ) (h : ∀ i, a i < b i) :
    ∃ p : ℝ[X], IsEhrhart (Set.Icc (embedZ a) (embedZ b)) p := by
  have hab (i : ι) : embedZ a i < embedZ b i := Int.cast_lt.mpr (h i)
  rw [← Set.pi_univ_Icc]
  apply IntegralHull.ehrhart
  · let f (s : ι → Bool) (i : ι) := if s i then a i else b i
    let T := fun i => ({embedZ a i, embedZ b i} : Set ℝ)
    have ht : embedZ '' (Set.range f) = Set.univ.pi T := by
      ext x
      constructor
      · rintro ⟨_,⟨s,rfl⟩,rfl⟩ i _
        by_cases hi : s i <;> simp [T,f,hi,embedGrid]
      intro hx
      refine ⟨_,⟨(fun i => decide (x i = embedZ a i)),rfl⟩,?_⟩
      funext i
      by_cases hi : x i = embedZ a i
      · simp [f,hi,embedGrid]
      have he : x i = embedZ b i := (Set.mem_insert_iff.mp (hx i (Set.mem_univ _))).resolve_left hi
      change ((if decide (x i = embedZ a i) then a i else b i : ℤ) : ℝ) = x i
      rw [ite_eq_right (by simp [hi])]
      exact he.symm
    refine ⟨Set.range f,Set.finite_range _,?_⟩
    rw [ht,convexHull_pi]
    simp [T,convexHull_pair,segment_eq_Icc (hab _).le]
  rw [interior_pi_set Set.finite_univ]
  simp only [interior_Icc]
  choose x hx using fun i => exists_between (hab i)
  exact ⟨x,fun i _ => hx i⟩

end AlgebraicLifting.Ehrhart
