import AlgebraicLifting.Intersection.FaceSimple

/-! # A local length-one intersection has invertible Jacobian -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Projective

open MvPolynomial MixedVolume

variable {ι K : Type} [Field K] {f : ι → MvPolynomial ι K} {x : ι → K}

/-- In dimension one the local algebra has no nonzero nilpotents. -/
theorem length_one_kernel (h : IsIsolatedZero f x) (hm : multiplicity f x = 1) :
    RingHom.ker (localReduction f x) = pointIdeal x := by
  have hn : Nontrivial (localIntersection f x) :=
    Module.nontrivial_of_finrank_pos (R := K) (by change 0 < multiplicity f x; omega)
  refine le_antisymm (Ideal.le_radical.trans h.kernel_radical.le) ?_
  intro p hp
  rw [← h.kernel_radical] at hp
  obtain ⟨n,hp⟩ := hp
  change localReduction f x (p ^ n) = 0 at hp
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_ne_zero' (1 : localIntersection f x)
    one_ne_zero).mp hm (localReduction f x p)
  have hc' : algebraMap K (localIntersection f x) c = localReduction f x p :=
    (Algebra.algebraMap_eq_smul_one c).trans hc
  rw [map_pow, ← hc', ← map_pow] at hp
  have hz : c ^ n = 0 := (algebraMap K (localIntersection f x)).injective (by rwa [map_zero])
  rw [RingHom.mem_ker, ← hc', eq_zero_of_pow_eq_zero hz, map_zero]

variable [Fintype ι] [DecidableEq ι]

theorem jacobian_of_length_one (h : IsIsolatedZero f x) (hm : multiplicity f x = 1) :
    (Matrix.of fun i j => eval x (pderiv j (f i))).det ≠ 0 := by
  have rep (i : ι) : ∃ (u : MvPolynomial ι K) (g : ι → MvPolynomial ι K),
      eval x u ≠ 0 ∧ ∑ j, g j * f j = u * (X i - C (x i)) := by
    have hp : X i - C (x i) ∈ RingHom.ker (localReduction f x) := by
      rw [length_one_kernel h hm]
      simp [pointIdeal, RingHom.mem_ker]
    obtain ⟨u,hu,he⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
      (pointIdeal x).primeCompl (pointRing x) _ _).mp ((localReduction_zero _ _ _).mp hp)
    obtain ⟨g,hg⟩ := Ideal.mem_span_range_iff_exists_fun.mp he
    exact ⟨u,g,hu,hg⟩
  choose u g hu hg using rep
  apply Matrix.det_ne_zero_of_left_inverse (B := Matrix.of fun i j =>
    (eval x (u i))⁻¹ * eval x (g i j))
  ext i j
  have he := congrArg (eval x) (congrArg (pderiv j) (hg i))
  simp only [map_sum, pderiv_mul, map_add, map_mul, h.1, mul_zero, zero_add, map_sub,
    eval_X, eval_C, sub_self, pderiv_C, sub_zero] at he
  simp only [Matrix.mul_apply, Matrix.of_apply, mul_assoc, ← Finset.mul_sum, he]
  rw [← mul_assoc, inv_mul_cancel₀ (hu i), one_mul]
  by_cases hij : i = j <;> simp [hij, pderiv_X, Matrix.one_apply]

/-- At a common rational zero, simplicity is equivalent to isolated local
length one over the ground field, in every characteristic. -/
theorem isolated_length_one_iff_jacobian (hz : ∀ i, eval x (f i) = 0) :
    IsIsolatedZero f x ∧ multiplicity f x = 1 ↔
      (Matrix.of fun i j => eval x (pderiv j (f i))).det ≠ 0 :=
  ⟨fun h => jacobian_of_length_one h.1 h.2,
    Intersection.simple_isolated_multiplicity f x hz⟩

/-- Without the zero condition, the coordinate polynomial at one would
have invertible derivative and would be counted despite missing the fiber. -/
theorem jacobian_away_from_zero (K : Type) [Field K] :
    let f : Unit → MvPolynomial Unit K := fun i => X i
    let x : Unit → K := fun _ => 1
    (Matrix.of fun i j => eval x (pderiv j (f i))).det ≠ 0 ∧ ¬ IsIsolatedZero f x := by
  intro f x
  constructor
  · simp [f, Matrix.det_unique]
  intro h
  have he := h.1 ()
  simp [f, x] at he

end AlgebraicLifting.Projective
