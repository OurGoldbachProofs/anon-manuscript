import AlgebraicLifting.Intersection.EdgeWeights
import AlgebraicLifting.MixedVolume.BoundaryCases

/-! # A finite set of weights for Bernstein's condition in the plane

When the prescribed polytopes equal the Newton polytopes, only common
edge normals have to be checked. All other initial systems have a
nonzero monomial row. This applies over arbitrary fields. -/

noncomputable section
namespace AlgebraicLifting.Intersection.Edge
open scoped Pointwise
open Set MeasureTheory

open MixedVolume MvPolynomial
variable {K : Type} [Field K]

def normals (P : MixedVolume.Poly (Fin 2)) : Finset (ℤ × ℤ) :=
  (planar P).edges.image (planar P).normal

def commonNormals (P : Fin 2 → MixedVolume.Poly (Fin 2)) :=
  normals (P 0) ∩ normals (P 1)

theorem newton_face_term (P : MixedVolume.Poly (Fin 2)) (p : MvPolynomial (Fin 2) K)
    (hp : P.body = hull (p.support.image Finsupp.equivFunOnFinite))
    (n : ℤ × ℤ) : ∃ e ∈ p.support, embed e ∈ lowerFace P (weight n) := by
  have hn : p.support.Nonempty := by
    by_contra! he
    have h := P.nonempty
    rw [hp,he] at h
    simp [hull] at h
  let R := newtonPoly p hn
  have hR : R.body = P.body := hp.symm
  obtain ⟨z,hz,he⟩ := Finset.exists_mem_eq_sup' (planar R).ne
    (fun z => Polygon.pairing n (Pick.embed z))
  change z ∈ (p.support.image Finsupp.equivFunOnFinite).image
    (fun v => ((v 0 : ℤ),(v 1 : ℤ))) at hz
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨e,hem,rfl⟩ := Finset.mem_image.mp hv
  refine ⟨e,hem,?_⟩
  have hm : embed e ∈ lowerFace R (weight n) := by
    rw [lower_iff]
    refine ⟨?_,?_⟩
    · rw [← planar_body]
      exact mem_image_of_mem _ (hull_mem (Finset.mem_image_of_mem _ hem))
    simp only [Pick.embed, Int.cast_natCast] at he
    exact he.symm
  unfold lowerFace at hm ⊢
  rw [hR] at hm
  exact hm

theorem normal_of_initial_zero (P : MixedVolume.Poly (Fin 2)) (p : MvPolynomial (Fin 2) K)
    (hp : P.body = hull (p.support.image Finsupp.equivFunOnFinite))
    (n : ℤ × ℤ) (hn : Int.gcd n.1 n.2 = 1)
    (x : Fin 2 → K) (hx : ∀ i, x i ≠ 0) (h : eval x (initialForm P (weight n) p) = 0) :
    n ∈ normals P := by
  rw [normals, Polygon.normals_iff]
  refine ⟨hn,?_⟩
  obtain ⟨e,he,hf⟩ := newton_face_term P p hp n
  by_contra! hs
  have hl : lowerFace P (weight n) = {embed e} := by
    apply Subset.antisymm _ (singleton_subset_iff.mpr hf)
    intro y hy
    exact (LinearEquiv.finTwoArrow ℝ ℝ).injective
      (hs ((lower_iff P n y).mp hy) ((lower_iff P n _).mp hf))
  rw [initialForm_of_singleton P _ p e hl,eval_monomial,Finsupp.prod] at h
  exact (mul_ne_zero (mem_support_iff.mp he)
    (Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hx i)))) h

theorem bernsteinCondition_iff_common (P : Fin 2 → MixedVolume.Poly (Fin 2))
    (f : Fin 2 → MvPolynomial (Fin 2) K)
    (hf : ∀ i, (P i).body = hull ((f i).support.image Finsupp.equivFunOnFinite)) :
    BernsteinCondition P f ↔ ∀ n ∈ commonNormals P,
      ∀ x, ¬ TorusZero (fun i => initialForm (P i) (weight n) (f i)) x := by
  constructor
  · intro h n hn
    have hm := (Finset.mem_inter.mp hn).1
    rw [normals,Polygon.normals_iff] at hm
    exact h (weight n) (weight_ne hm.1)
  intro h w hw x hx
  obtain ⟨n,d,hn,hd,he⟩ := primitive_weight w hw
  have hy : TorusZero (fun i => initialForm (P i) (weight n) (f i)) x := by
    refine ⟨hx.1,fun i => ?_⟩
    change eval x (initialForm (P i) (weight n) (f i)) = 0
    rw [← initial_weight (P i) (f i) w n hd he]
    exact hx.2 i
  have hn' (i) := normal_of_initial_zero (P i) (f i) (hf i) n hn x hy.1 (hy.2 i)
  exact h n (Finset.mem_inter.mpr ⟨hn' 0,hn' 1⟩) x hy

theorem bernsteinCondition_no_common (P : Fin 2 → MixedVolume.Poly (Fin 2))
    (f : Fin 2 → MvPolynomial (Fin 2) K)
    (hf : ∀ i, (P i).body = hull ((f i).support.image Finsupp.equivFunOnFinite))
    (h : Disjoint (normals (P 0)) (normals (P 1))) : BernsteinCondition P f := by
  apply (bernsteinCondition_iff_common P f hf).mpr
  intro n hn
  obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hn
  exact False.elim (Finset.disjoint_left.mp h h₁ h₂)

end AlgebraicLifting.Intersection.Edge
