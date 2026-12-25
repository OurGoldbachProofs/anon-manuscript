import AlgebraicLifting.Intersection.FaceLeading

/-! # The face obstruction to escape

For a perturbation over a valued extension, a torus solution whose coordinates
have commensurable orders must have order zero in every coordinate. -/
noncomputable section
namespace AlgebraicLifting.Intersection
open MvPolynomial MixedVolume IsLocalRing

variable {ι K E : Type} [Fintype ι] [Field K] [Field E] [Algebra K E]
  (A : ValuationSubring E) [A.valuation.IsTrivialOn K]

theorem scale_row {π : E} (hπ : π ≠ 0) (hπ' : A.valuation π < 1)
    (w : ι → ℤ) (x : ι → E) (u : ι → A) (hx : ∀ i, x i = π ^ w i * (u i : E))
    (P : MixedVolume.Poly ι) (a : ℤ)
    (ha : ∀ v : ι → ℕ, embed v ∈ P.body →
      a ≤ orderAt w v ∧ (embed v ∈ lowerFace P w ↔ orderAt w v = a))
    (p : MvPolynomial ι K) (hp : p ∈ slice K P.body) :
    ∃ b : A, A.subtype b = π ^ (-a) * aeval x p ∧
      residue A b = aeval (fun i => residue A (u i)) (initialForm P w p) := by
  classical
  choose! b hb hr using fun (d : ι →₀ ℕ) (hd : d ∈ p.support) =>
    scale_term A hπ hπ' w x u hx a d (p.coeff d) (ha d (mem_slice.mp hp d hd)).1
  refine ⟨∑ d ∈ p.support, b d,?_,?_⟩
  · conv_rhs => rw [p.as_sum]
    rw [map_sum,map_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl hb
  rw [map_sum,initialForm,map_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases he : orderAt w d = a <;> simp only [hr d hd, (ha d (mem_slice.mp hp d hd)).2, he,
    ↓reduceIte]

theorem leading_zero {π : E} (hπ : π ≠ 0) (hπ' : A.valuation π < 1)
    (w : ι → ℤ) (x : ι → E) (u : ι → A) (hx : ∀ i, x i = π ^ w i * (u i : E))
    (P : MixedVolume.Poly ι) (p q : MvPolynomial ι K)
    (hp : p ∈ slice K P.body) (hq : q ∈ slice K P.body)
    {t : E} (ht : A.valuation t < 1) (he : aeval x p + t * aeval x q = 0) :
    aeval (fun i => residue A (u i)) (initialForm P w p) = 0 := by
  obtain ⟨a,ha⟩ := minimum_order P w
  obtain ⟨b,hb,hr⟩ := scale_row A hπ hπ' w x u hx P a ha p hp
  obtain ⟨c,hc,_⟩ := scale_row A hπ hπ' w x u hx P a ha q hq
  let t' : A := ⟨t,A.mem_of_valuation_le_one _ ht.le⟩
  have ht' : residue A t' = 0 := by
    rw [residue_eq_zero_iff,A.valuation_lt_one_iff]
    exact ht
  have hsum : b + t' * c = 0 := by
    apply Subtype.ext
    change A.subtype (b + t' * c) = (0 : E)
    rw [map_add,map_mul,hb,hc]
    change π ^ (-a) * aeval x p + t * (π ^ (-a) * aeval x q) = 0
    rw [mul_left_comm t,← mul_add,he,mul_zero]
  have hh := congrArg (residue A) hsum
  rwa [map_add,map_mul,ht',zero_mul,add_zero,map_zero,hr] at hh

theorem BernsteinCondition.noEscape [IsAlgClosed K]
    {P : ι → MixedVolume.Poly ι} {f : ι → MvPolynomial ι K} (hc : BernsteinCondition P f)
    (hs : ∀ i, f i ∈ slice K (P i).body) (g : ι → MvPolynomial ι K)
    (hg : ∀ i, g i ∈ slice K (P i).body)
    {π : E} (hπ : π ≠ 0) (hπ' : A.valuation π < 1)
    (w : ι → ℤ) (x : ι → E) (hx : ∀ i, A.valuation (x i) = A.valuation π ^ w i)
    {t : E} (ht : A.valuation t < 1) (he : ∀ i, aeval x (f i) + t * aeval x (g i) = 0) :
    w = 0 := by
  obtain ⟨u,hu,hu'⟩ := normalize_coordinates A hπ w x hx
  by_contra hw
  exact hc.noExtension w hw _ hu' (fun i =>
    leading_zero A hπ hπ' w x u hu (P i) (f i) (g i) (hs i) (hg i) ht (he i))

end AlgebraicLifting.Intersection
