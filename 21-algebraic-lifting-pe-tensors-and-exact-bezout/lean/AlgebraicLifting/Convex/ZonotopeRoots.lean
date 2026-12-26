import AlgebraicLifting.Convex.BinomialFaces
import AlgebraicLifting.Convex.SkewPrism

/-! A determinant test for nondegeneracy of factored rows, and an exact
three-variable intersection on an oblique lattice parallelepiped. -/
set_option Elab.async false
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace AlgebraicLifting.Convex
open MeasureTheory Filter Topology Finset MixedVolume
open scoped Pointwise
variable {ι : Type} [Fintype ι]
open MvPolynomial Intersection
variable {α K : Type} [Field K]

theorem factor_lattice (v : α → ι → ℕ) (s : Finset α) :
    ∃ P : MixedVolume.Poly ι, P.body = factorBody v s := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨⟨{0},by simp⟩,?_⟩
    simp [MixedVolume.Poly.body,hull,factorBody,convexHull_singleton,
      show embed (0 : ι → ℕ) = 0 by ext; simp [embed]]
    rfl
  | insert i s hi ih =>
    obtain ⟨P,hp⟩ := ih
    have hs : ({0,v i} + P.verts : Finset (ι → ℕ)).Nonempty := by
      obtain ⟨x,hx⟩ := P.ne
      exact ⟨0+x,mem_add.mpr ⟨0,by simp,x,hx,rfl⟩⟩
    refine ⟨⟨_,hs⟩,?_⟩
    change hull ({0,v i} + P.verts) = _
    rw [← blockVertices_add,hull_edge,← MixedVolume.Poly.body,hp,factorBody,factorBody,sum_insert hi]

def factorPoly (v : α → ι → ℕ) (s : Finset α) := (factor_lattice v s).choose

theorem factorPoly_body (v : α → ι → ℕ) (s : Finset α) :
    (factorPoly v s).body = factorBody v s := (factor_lattice v s).choose_spec

theorem factor_slice (v : α → ι → ℕ) (c : α → K) (s : Finset α) :
    factorRow v c s ∈ MixedVolume.slice K (factorPoly v s).body := by
  rw [factorPoly_body]; exact factor_mem _ _ _

theorem initial_factor_iff (v : α → ι → ℕ) {c : α → K} (hc : ∀ j, c j ≠ 0)
    (w : ι → ℤ) (x : ι → K) (hx : ∀ j, x j ≠ 0) (s : Finset α) :
    eval x (initialForm (factorPoly v s) w (factorRow v c s)) = 0 ↔
      ∃ j ∈ s, orderAt w (v j) = 0 ∧ eval x (atom K (v j)) = c j := by
  obtain ⟨t,ht,he⟩ := factor_face v hc w x hx s
  rw [← factorPoly_body] at ht
  rw [← facePart_initial w t _ _ (factor_slice v c s) ht.1 ht.2]
  exact he

theorem independent_factors [DecidableEq ι] (v : ι → ι → ℕ)
    (hd : (Matrix.of (fun i j => (v i j : ℤ))).det ≠ 0) (c : ι → ι → K)
    (hc : ∀ i j, c i j ≠ 0) (hi : ∀ j, Function.Injective (fun i => c i j)) :
    BernsteinCondition (fun _ => factorPoly v univ) (fun i => factorRow v (c i) univ) := by
  intro w hw x hx
  have H (i) : ∃ j, orderAt w (v j) = 0 ∧ eval x (atom K (v j)) = c i j := by
    simpa using (initial_factor_iff v (hc i) w x hx.1 univ).mp (hx.2 i)
  choose r hr he using H
  have hr' : Function.Injective r := by
    intro i k e
    apply hi (r k)
    have h := he i
    rw [e] at h
    exact h.symm.trans (he k)
  apply hw
  apply Matrix.eq_zero_of_mulVec_eq_zero hd
  funext j
  obtain ⟨i,rfl⟩ := Finite.surjective_of_injective hr' j
  simpa only [Matrix.mulVec,dotProduct,Matrix.of_apply,Pi.zero_apply,mul_comm,orderAt] using hr i

namespace Prism

theorem edge_det : (Matrix.of (fun i j => (edges i j : ℤ))).det = 2 := by
  norm_num [Matrix.det_fin_three,edges]

theorem skew_multiplicity [IsAlgClosed K] (c : Index → Index → K)
    (hc : ∀ i j, c i j ≠ 0) (hi : ∀ j, Function.Injective (fun i => c i j)) :
    let f := fun i => factorRow edges (c i) univ
    ∃ Z : Finset (Index → K), (∀ x, x ∈ Z ↔ TorusZero f x) ∧
      (∀ x ∈ Z, IsIsolatedZero f x) ∧ (∑ x ∈ Z, MixedVolume.multiplicity f x) = 12 := by
  obtain ⟨Z,hz,hs,he⟩ := bernstein _ _ (fun i => factor_slice edges (c i) univ)
    (independent_factors edges (by rw [edge_det]; decide) c hc hi)
  refine ⟨Z,hz,hs,?_⟩
  simp_rw [factorPoly_body] at he
  have hv : mixedVolume (fun _ : Index => short) = 12 := by
    have h : Body short := zonotope_body _
    rw [mixedVolume_unmixed _ h.convex h.ne,short_volume]
    norm_num [Nat.factorial]
  exact_mod_cast he.trans hv

theorem twelve [IsAlgClosed K] :
    ∃ f : Index → MvPolynomial Index K, (∀ i, f i ∈ MixedVolume.slice K short) ∧
      BernsteinCondition (fun _ => factorPoly edges univ) f ∧
      ∃ Z : Finset (Index → K), (∀ x, x ∈ Z ↔ TorusZero f x) ∧
      (∀ x ∈ Z, IsIsolatedZero f x) ∧ (∑ x ∈ Z, MixedVolume.multiplicity f x) = 12 := by
  let e := Infinite.natEmbedding K
  let c := fun (i _ : Index) => e (i.val+1) - e 0
  have hc (i j) : c i j ≠ 0 := sub_ne_zero.mpr (e.injective.ne (Nat.succ_ne_zero _))
  have hi (j) : Function.Injective (fun i => c i j) :=
    fun _ _ h => Fin.ext (Nat.succ.inj (e.injective (sub_left_inj.mp h)))
  exact ⟨_,fun i => factor_mem edges (c i) _,
    independent_factors edges (by rw [edge_det]; decide) c hc hi,skew_multiplicity c hc hi⟩

end Prism

end AlgebraicLifting.Convex
