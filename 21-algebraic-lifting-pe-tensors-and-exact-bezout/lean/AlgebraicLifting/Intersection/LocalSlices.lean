import AlgebraicLifting.Intersection.SeriesIndependence
import AlgebraicLifting.Intersection.SeriesDifference
import AlgebraicLifting.MixedVolume.LiftEvaluation

/-! # Fitting local bases into arbitrary shifted slices -/
noncomputable section
namespace AlgebraicLifting.Intersection
open MixedVolume MvPolynomial Finset

variable {K ι S A : Type} [Field K] [Fintype A]

theorem representatives_bounded [Fintype ι] (p : A → MvPolynomial ι K) :
    ∃ N : ℕ, ∀ b, p b ∈ slice K (blockPoly (fun _ : ι => ()) (fun _ => N)) := by
  classical
  let τ := fun _ : ι => ()
  let d (m : ι →₀ ℕ) := ∑ i : {i // τ i = ()}, m i
  refine ⟨univ.sup fun b => (p b).support.sup d, fun b => mem_slice.mpr ?_⟩
  intro m hm
  apply (mem_blockPoly_iff _ _ _).mpr
  rintro ⟨⟩
  exact (le_sup (f := d) hm).trans (le_sup (f := fun a => (p a).support.sup d) (mem_univ b))

theorem local_unit_cancel (x : ι → K) (q p : MvPolynomial ι K) (hq : eval x q ≠ 0)
    (I : Ideal (pointRing x)) (h : algebraMap _ (pointRing x) (p*q) ∈ I) :
    algebraMap _ (pointRing x) p ∈ I := by
  have hu := IsLocalization.map_units (pointRing x)
    (⟨q,hq⟩ : (pointIdeal x).primeCompl)
  rw [map_mul] at h
  exact (I.mul_unit_mem_iff_mem hu).mp h

variable [Fintype ι]

theorem local_basis_dimension (f : ι → MvPolynomial ι K)
    (x : S → ι → K) (h : ∀ s, IsIsolatedZero f (x s))
    (p : A → MvPolynomial ι K)
    (hp : ∀ c : A → K, (∀ s, algebraMap _ (pointRing (x s)) (∑ b, c b • p b) ∈
      equationIdeal f (x s)) → ∀ b, c b = 0)
    (F : ι → MvPolynomial ι (PowerSeries K))
    (hf : ∀ i, MvPolynomial.map PowerSeries.constantCoeff (F i) = f i)
    (P : ι → MixedVolume.Poly ι) {B : Set (ι → ℝ)} (hc : IsCompact B)
    (hs : ∀ b, p b ∈ slice K B)
    (hx : (∀ i, 0 ∈ (P i).body) ∨ (∀ s i, x s i ≠ 0))
    {J : Family ι (GenericField K)} (hle : J ≤ space (GenericField K) P B)
    (hJ : ∀ n, ∀ a ∈ J n, a ∈ (rowIdeal F).map (MvPolynomial.map (extendSeries K)))
    (n : ι →₀ ℕ) : Fintype.card A ≤ dimension (space (GenericField K) P B) J n := by
  obtain ⟨q, hq, hu⟩ := region_multiplier P x hx n
  let v := fun b => p b * q
  refine dimension_of_independent (space_finite _ P hc n) hle
    (fun b => MvPolynomial.map (extendConstants K) (v b))
    (fun b => map_slice _ (mul_slice (hs b) hq)) (independent_modulo _ v ?_)
  intro c hm
  refine hp (fun b => PowerSeries.constantCoeff (c b)) (fun s => ?_)
  have he := specialize_relation f (h s) F hf _ (hJ n _ hm)
  apply local_unit_cancel (x s) q _ (hu s)
  have hC : (PowerSeries.constantCoeff.comp PowerSeries.C : K →+* K) = RingHom.id K :=
    by ext; simp
  rw [map_sum] at he
  simp only [map_mul, map_C, MvPolynomial.map_map, hC, MvPolynomial.map_id, v,
    ← mul_assoc] at he
  rw [sum_mul]
  simp only [smul_eq_C_mul]
  exact he

end AlgebraicLifting.Intersection
