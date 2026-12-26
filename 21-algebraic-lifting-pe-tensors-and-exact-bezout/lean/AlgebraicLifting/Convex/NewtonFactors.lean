import AlgebraicLifting.Convex.ZonotopeRoots
import AlgebraicLifting.Intersection.NewtonProduct

/-! Exact Newton bodies of factored binomial systems. -/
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

open scoped Classical in
def supportHull (p : MvPolynomial ι K) :=
  hull (p.support.image Finsupp.equivFunOnFinite)

theorem supportHull_mem (p : MvPolynomial ι K) {e : ι →₀ ℕ} (he : e ∈ p.support) :
    embed e ∈ supportHull p := hull_mem (mem_image_of_mem Finsupp.equivFunOnFinite he)

theorem supportHull_min (p : MvPolynomial ι K) {S : Set (ι → ℝ)} (hc : Convex ℝ S)
    (hp : p ∈ MixedVolume.slice K S) : supportHull p ⊆ S := by
  apply convexHull_min _ hc
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨e,he,rfl⟩ := mem_image.mp hy
  exact mem_slice.mp hp e he

theorem support_bound (p : MvPolynomial ι K) (w : ι → ℝ) (L : (ι → ℝ) →L[ℝ] ℝ)
    (hw : ∀ e : ι →₀ ℕ, Finsupp.weight w e = L (embed e)) (r : ℝ)
    (hr : ∀ e ∈ p.support, Finsupp.weight w e ≤ r) : ∀ x ∈ supportHull p, L x ≤ r := by
  suffices supportHull p ⊆ {x | L x ≤ r} from fun _ hx => this hx
  apply convexHull_min _ (convex_halfSpace_le L.toLinearMap.isLinear _)
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨e,he,rfl⟩ := mem_image.mp hy
  exact (hw e).symm.trans_le (hr e he)

theorem supportHull_mul (p q : MvPolynomial ι K) :
    supportHull (p*q) = supportHull p + supportHull q := by
  classical
  refine Set.Subset.antisymm (supportHull_min _ ((convex_convexHull _ _).add
    (convex_convexHull _ _)) (mul_slice
      (mem_slice.mpr fun _ he => supportHull_mem p he)
      (mem_slice.mpr fun _ he => supportHull_mem q he))) ?_
  rintro _ ⟨x,hx,y,hy,rfl⟩
  by_contra hn
  have hc : IsCompact (supportHull (p*q)) := compact_hull _
  have hv : Convex ℝ (supportHull (p*q)) := convex_convexHull _ _
  obtain ⟨L,r,hl,hr⟩ := geometric_hahn_banach_closed_point hv hc.isClosed hn
  obtain ⟨w,hw⟩ := weight_of_linear L
  have ne (f : MvPolynomial ι K) {z : ι → ℝ} (h : z ∈ supportHull f) :
      f.support.Nonempty := by
    by_contra! h'
    simp [supportHull,hull,h'] at h
  obtain ⟨u,hu,hm⟩ := p.support.exists_max_image (Finsupp.weight w) (ne p hx)
  obtain ⟨v,hv',hk⟩ := q.support.exists_max_image (Finsupp.weight w) (ne q hy)
  obtain ⟨d,hd,he⟩ := newton_peak w p q hu hv' hm hk
  have hc' := add_le_add (support_bound p w L hw _ hm x hx) (support_bound q w L hw _ hk y hy)
  rw [← he,hw,← map_add] at hc'
  exact (not_le.mpr ((hl _ (supportHull_mem _ hd)).trans hr)) hc'

theorem binomial_hull {v : ι → ℕ} (hv : v ≠ 0) {c : K} (hc : c ≠ 0) :
    supportHull (binomial v c) = segment ℝ 0 (embed v) := by
  classical
  apply Set.Subset.antisymm (supportHull_min _ (convex_segment _ _) (binomial_mem _ _))
  let e := Finsupp.equivFunOnFinite.symm v
  have he : e ≠ 0 := by
    intro h
    apply hv
    ext i
    simpa [e] using DFunLike.congr_fun h i
  have ez : Finsupp.equivFunOnFinite.symm (0 : ι → ℕ) = 0 := by ext; simp
  have hz : 0 ∈ (binomial v c).support := by
    simp [mem_support_iff,binomial,atom,Core.term,coeff_monomial,ez,he,hc,← show e = Finsupp.equivFunOnFinite.symm v from rfl]
  have hy : e ∈ (binomial v c).support := by
    rw [mem_support_iff,binomial,constant_atom,coeff_sub,coeff_smul,MvPolynomial.coeff_one]
    simp [atom,Core.term,coeff_monomial,Ne.symm he,← show e = Finsupp.equivFunOnFinite.symm v from rfl]
  apply (show Convex ℝ (supportHull (binomial v c)) from convex_convexHull _ _).segment_subset
  · simpa [show embed (0 : ι → ℕ) = 0 by ext; simp [embed]] using supportHull_mem _ hz
  simpa [e,show ⇑(Finsupp.equivFunOnFinite.symm v) = v from
    Finsupp.equivFunOnFinite.apply_symm_apply v] using supportHull_mem _ hy

theorem factor_hull {v : α → ι → ℕ} {c : α → K} (hv : ∀ j, v j ≠ 0)
    (hc : ∀ j, c j ≠ 0) (s : Finset α) :
    supportHull (factorRow v c s) = (factorPoly v s).body := by
  classical
  rw [factorPoly_body,factorRow,factorBody]
  induction s using Finset.induction_on with
  | empty =>
    simp [supportHull,hull]
    rfl
  | insert i s hi ih => rw [prod_insert hi,sum_insert hi,supportHull_mul,binomial_hull (hv i) (hc i),ih]

end AlgebraicLifting.Convex
