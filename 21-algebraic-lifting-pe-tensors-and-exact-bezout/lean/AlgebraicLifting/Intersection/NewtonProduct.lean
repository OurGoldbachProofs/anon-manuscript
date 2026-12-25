import AlgebraicLifting.MixedVolume.Slices

/-! # Cancellation of a Newton polytope

A supporting linear functional attains its maximum on the product at
the sum of the individual maxima. Indeed its two top homogeneous
components multiply without cancellation of the entire component. -/
noncomputable section
namespace AlgebraicLifting.Intersection
open MvPolynomial MixedVolume
open scoped Pointwise

variable {ι K : Type}

section
variable [Field K]

theorem top_component_ne_zero (w : ι → ℝ) (p : MvPolynomial ι K) {e : ι →₀ ℕ}
    (he : e ∈ p.support) :
    weightedHomogeneousComponent w (Finsupp.weight w e) p ≠ 0 := by
  intro h
  have hg := congrArg (fun r : MvPolynomial ι K => r.coeff e) h
  exact (mem_support_iff.mp he) (by simpa [coeff_weightedHomogeneousComponent] using hg)

theorem top_component_mul (w : ι → ℝ) (p q : MvPolynomial ι K) {a b : ℝ}
    (hp : ∀ e ∈ p.support, Finsupp.weight w e ≤ a)
    (hq : ∀ e ∈ q.support, Finsupp.weight w e ≤ b)
    (d : ι →₀ ℕ) (hd : Finsupp.weight w d = a + b) :
    (p * q).coeff d =
      (weightedHomogeneousComponent w a p * weightedHomogeneousComponent w b q).coeff d := by
  classical
  rw [coeff_mul,coeff_mul]
  apply Finset.sum_congr rfl
  intro z hz
  rw [coeff_weightedHomogeneousComponent,coeff_weightedHomogeneousComponent]
  by_cases h₁ : z.1 ∈ p.support
  · by_cases h₂ : z.2 ∈ q.support
    · have he : Finsupp.weight w z.1 + Finsupp.weight w z.2 = a + b := by
        rw [← map_add,Finset.HasAntidiagonal.mem_antidiagonal.mp hz,hd]
      have ha := hp _ h₁
      have hb := hq _ h₂
      rw [ite_eq_left (show Finsupp.weight w z.1 = a by linarith),
        ite_eq_left (show Finsupp.weight w z.2 = b by linarith)]
    simp [notMem_support_iff.mp h₂]
  simp [notMem_support_iff.mp h₁]

theorem newton_peak (w : ι → ℝ) (p q : MvPolynomial ι K) {u v : ι →₀ ℕ}
    (hu : u ∈ p.support) (hv : v ∈ q.support)
    (hp : ∀ e ∈ p.support, Finsupp.weight w e ≤ Finsupp.weight w u)
    (hq : ∀ e ∈ q.support, Finsupp.weight w e ≤ Finsupp.weight w v) :
    ∃ d ∈ (p * q).support, Finsupp.weight w d = Finsupp.weight w u + Finsupp.weight w v := by
  obtain ⟨d,hd⟩ := support_nonempty.mpr
    (mul_ne_zero (top_component_ne_zero w p hu) (top_component_ne_zero w q hv))
  have he : Finsupp.weight w d = Finsupp.weight w u + Finsupp.weight w v :=
    ((weightedHomogeneousComponent_isWeightedHomogeneous (w := w) _ p).mul
      (weightedHomogeneousComponent_isWeightedHomogeneous (w := w) _ q)) (mem_support_iff.mp hd)
  refine ⟨d,mem_support_iff.mpr ?_,he⟩
  rw [top_component_mul w p q hp hq d he]
  exact mem_support_iff.mp hd

end

variable [Fintype ι] [Field K]

theorem weight_of_linear (L : (ι → ℝ) →L[ℝ] ℝ) :
    ∃ w : ι → ℝ, ∀ e : ι →₀ ℕ, Finsupp.weight w e = L (embed e) := by
  classical
  refine ⟨fun i => L (Pi.single i 1),fun e => ?_⟩
  have he : embed e = ∑ i, e i • (Pi.single i (1 : ℝ) : ι → ℝ) := by
    ext j
    simp [embed, Finset.sum_apply, Pi.single_apply]
  rw [he,map_sum,Finsupp.weight_eq_sum]
  exact Finset.sum_congr rfl fun i _ => (map_nsmul _ _ _).symm

/-- Cancelling the Newton summand from a support constraint. -/
theorem newton_cancel (p q : MvPolynomial ι K) (hp : p ≠ 0)
    (U : Set (ι → ℝ)) (hu : IsCompact U) (hv : Convex ℝ U) (hne : U.Nonempty)
    (hm : p * q ∈ slice K (U + hull (p.support.image Finsupp.equivFunOnFinite))) :
    q ∈ slice K U := by
  classical
  rw [mem_slice]
  intro e he
  by_contra h
  obtain ⟨L,r,hU,hr⟩ := geometric_hahn_banach_closed_point hv hu.isClosed h
  obtain ⟨x₀,hx₀,hL⟩ := hu.exists_isMaxOn hne L.continuous.continuousOn
  obtain ⟨w,hw⟩ := weight_of_linear L
  obtain ⟨u,hu',hmax⟩ := p.support.exists_max_image (Finsupp.weight w)
    (support_nonempty.mpr hp)
  obtain ⟨v,hv',hmax'⟩ := q.support.exists_max_image (Finsupp.weight w) ⟨e,he⟩
  obtain ⟨d,hd,hd'⟩ := newton_peak w p q hu' hv' hmax hmax'
  have hbound : hull (p.support.image Finsupp.equivFunOnFinite) ⊆
      {x | L x ≤ Finsupp.weight w u} := by
    apply convexHull_min _ (convex_halfSpace_le L.toLinearMap.isLinear _)
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
    change L (embed a) ≤ _
    rw [← hw]
    exact hmax a ha
  obtain ⟨x,hx,y,hy,hxy⟩ := Set.mem_add.mp (mem_slice.mp hm _ hd)
  have hy' : L y ≤ Finsupp.weight w u := hbound hy
  have hv'' := hmax' e he
  rw [hw e] at hv''
  rw [hw d,← hxy,map_add] at hd'
  have hle : L x ≤ L x₀ := hL hx
  linarith [hU x₀ hx₀]

end AlgebraicLifting.Intersection
