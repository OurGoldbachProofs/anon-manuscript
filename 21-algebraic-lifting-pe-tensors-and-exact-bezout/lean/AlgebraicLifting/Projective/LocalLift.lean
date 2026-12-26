import AlgebraicLifting.Intersection.FaceSimple

/-! # Coordinates and the universal property of a rational local intersection -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Projective

open MvPolynomial MixedVolume

variable {ι K R : Type} [Field K] [CommRing R] [Algebra K R]
  {f : ι → MvPolynomial ι K} {x : ι → K}

/-- The images of polynomial coordinates determine an algebra map out of the local ring. -/
theorem local_ext {φ ψ : localIntersection f x →ₐ[K] R}
    (h : ∀ i, φ (localReduction f x (X i)) = ψ (localReduction f x (X i))) : φ = ψ := by
  apply Ideal.Quotient.algHom_ext K
  apply IsLocalization.algHom_ext (pointIdeal x).primeCompl
  exact MvPolynomial.algHom_ext h

theorem local_lift (φ : MvPolynomial ι K →ₐ[K] R)
    (hu : ∀ p, eval x p ≠ 0 → IsUnit (φ p)) (hz : ∀ i, φ (f i) = 0) :
    ∃ ψ : localIntersection f x →ₐ[K] R, ∀ p, ψ (localReduction f x p) = φ p := by
  have hu' (b : (pointIdeal x).primeCompl) : IsUnit (φ b.val) := hu _ b.property
  let ψ : pointRing x →ₐ[K] R := IsLocalization.liftAlgHom hu'
  have he (p) : ψ (algebraMap _ (pointRing x) p) = φ p := IsLocalization.lift_eq hu' p
  have h : equationIdeal f x ≤ RingHom.ker ψ := by
    apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (he _).trans (hz i)
  exact ⟨Ideal.Quotient.liftₐ _ ψ (fun _ hp => h hp), he⟩

theorem local_row (f : ι → MvPolynomial ι K) (x : ι → K) (i : ι) :
    localReduction f x (f i) = 0 :=
  (localReduction_zero _ _ _).mpr
    (Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self i)))

theorem local_unit (f : ι → MvPolynomial ι K) {b : MvPolynomial ι K} (h : eval x b ≠ 0) :
    IsUnit (localReduction f x b) :=
  (IsLocalization.map_units (pointRing x) (⟨b,h⟩ : (pointIdeal x).primeCompl)).map
    (Ideal.Quotient.mk (equationIdeal f x))

theorem unit_of_product {A : Type} [CommRing A] {a b c : A}
    (h : a * b = c) (hc : IsUnit c) : IsUnit a :=
  isUnit_of_mul_isUnit_left (h.symm ▸ hc)

theorem local_residue (hz : ∀ i, eval x (f i) = 0) :
    ∃ ρ : localIntersection f x →ₐ[K] K,
      (∀ p, ρ (localReduction f x p) = eval x p) ∧
      ∀ a, ρ a ≠ 0 → IsUnit a := by
  obtain ⟨ρ,hρ⟩ := local_lift (x := x) (f := f) (aeval x)
    (fun p hp => by rw [aeval_eq_eval]; exact isUnit_iff_ne_zero.mpr hp)
    (fun i => by rw [aeval_eq_eval]; exact hz i)
  simp only [aeval_eq_eval] at hρ
  refine ⟨ρ,hρ,fun a ha => ?_⟩
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨⟨p,b⟩,he⟩ := IsLocalization.surj (pointIdeal x).primeCompl z
  have he' : Ideal.Quotient.mk (equationIdeal f x) z * localReduction f x b.val =
      localReduction f x p := by
    simp only [localReduction, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom',
      Ideal.Quotient.mkₐ_eq_mk]
    rw [← map_mul, he]
  have hn : eval x p ≠ 0 := by
    rw [← hρ p, ← he', map_mul, hρ]
    exact mul_ne_zero ha b.property
  exact unit_of_product (A := localIntersection f x) (a := Ideal.Quotient.mk (equationIdeal f x) z)
    (b := localReduction f x b.val) (c := localReduction f x p) he' (local_unit f hn)

theorem local_nil {p : MvPolynomial ι K} (h : IsIsolatedZero f x) (hp : eval x p = 0) :
    IsNilpotent (localReduction f x p) := by
  have hm : p ∈ pointIdeal x := hp
  rw [← h.kernel_radical] at hm
  obtain ⟨n,hn⟩ := hm
  exact ⟨n, by rw [← map_pow]; exact hn⟩

theorem isolated_of_nil (hz : ∀ i, eval x (f i) = 0)
    (hn : ∀ p, eval x p = 0 → IsNilpotent (localReduction f x p)) :
    IsIsolatedZero f x := by
  refine ⟨hz, fun P hP hf hle => le_antisymm hle ?_⟩
  have h : Ideal.span (Set.range f) ≤ P := Ideal.span_le.mpr (by
    rintro _ ⟨i,rfl⟩
    exact hf i)
  intro p hp
  obtain ⟨n,he⟩ := hn p hp
  rw [← map_pow] at he
  obtain ⟨u,hu,hup⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    (pointIdeal x).primeCompl (pointRing x) _ _).mp ((localReduction_zero _ _ _).mp he)
  exact hP.mem_of_pow_mem n ((hP.mem_or_mem (h hup)).resolve_left (fun h' => hu (hle h')))

/-- Nilpotence on the coordinate differences
propagates to every polynomial vanishing at the point. -/
theorem nil_of_coordinates [Fintype ι] (φ : MvPolynomial ι K →ₐ[K] R)
    (hn : ∀ i, IsNilpotent (φ (X i - C (x i)))) (p : MvPolynomial ι K) (hp : eval x p = 0) :
    IsNilpotent (φ p) := by
  obtain ⟨g,hg,_⟩ := Intersection.divided_row x p
  rw [hp, map_zero, sub_zero] at hg
  rw [hg, map_sum]
  apply (nilradical R).sum_mem
  intro i _
  rw [map_mul]
  exact (nilradical R).mul_mem_left _ (hn i)

/-- Every rational specialization of the localized algebra has the given center.
A polynomial with nonzero value there maps to a unit. -/
theorem centered (ρ : localIntersection f x →ₐ[K] K) (p : MvPolynomial ι K) :
    ρ (localReduction f x p) = eval x p := by
  let c := ρ (localReduction f x p)
  by_contra h
  have hu := (local_unit (x := x) f (b := p - C c) (by
    rw [map_sub,eval_C]
    exact sub_ne_zero.mpr (Ne.symm h))).map ρ
  apply hu.ne_zero
  rw [map_sub, map_sub, algHom_C, AlgHom.commutes]
  exact sub_self _

/-- An embedding into an isolated rational local intersection precludes a
positive-dimensional branch through the source point. -/
theorem isolated_of_embedding {γ : Type} {g : γ → MvPolynomial γ K} {y : γ → K}
    (h : IsIsolatedZero f x) (hy : ∀ i, eval y (g i) = 0)
    (φ : localIntersection g y →ₐ[K] localIntersection f x) (hi : Function.Injective φ) :
    IsIsolatedZero g y := by
  obtain ⟨ρ,hρ,_⟩ := local_residue h.1
  refine isolated_of_nil hy (fun p hp => ?_)
  obtain ⟨q,hq⟩ := h.reduction_surjective (φ (localReduction g y p))
  have hz : eval x q = 0 := by
    rw [← hρ, hq]
    exact (centered (ρ.comp φ) p).trans hp
  obtain ⟨n,hn⟩ := local_nil h hz
  exact ⟨n, hi (by rw [map_pow, ← hq, hn, map_zero])⟩

end AlgebraicLifting.Projective
