import AlgebraicLifting.Intersection.FaceFinite

/-! # A nonsingular zero has local length one

Form a polynomial matrix of divided differences. Its specialization is
the Jacobian. The adjugate shows that the determinant carries the point
ideal into the equation ideal and becomes a unit after localization. -/
noncomputable section
namespace AlgebraicLifting.Intersection
open MvPolynomial MixedVolume Matrix

variable {ι K : Type} [Fintype ι] [Field K]

theorem divided_row (x : ι → K) (p : MvPolynomial ι K) :
    ∃ g : ι → MvPolynomial ι K, p - C (eval x p) = ∑ j, g j * (X j - C (x j)) ∧
      ∀ j, eval x (g j) = eval x (pderiv j p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0, by simp, by simp⟩
  | add p q hp hq =>
    obtain ⟨g,hg,hg'⟩ := hp
    obtain ⟨h,hh,hh'⟩ := hq
    refine ⟨g+h, ?_, fun j => ?_⟩
    · rw [map_add,map_add,add_sub_add_comm,hg,hh]
      simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
    simp only [Pi.add_apply,map_add,hg',hh']
  | mul_X p i hp =>
    obtain ⟨g,hg,hg'⟩ := hp
    refine ⟨fun j => g j * X i + if i = j then C (eval x p) else 0, ?_, fun j => ?_⟩
    · simp only [add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,Finset.sum_ite_eq,
        Finset.mem_univ,↓reduceIte,map_mul,eval_X]
      have he : ∑ j, g j * X i * (X j - C (x j)) =
          (p - C (eval x p)) * X i := by
        rw [hg,Finset.sum_mul]
        exact Finset.sum_congr rfl (fun j _ => mul_right_comm _ _ _)
      rw [he]
      ring
    by_cases he : i = j <;> simp [he,pderiv_X,hg'] <;> ring

variable [DecidableEq ι]

theorem jacobian_annihilator (f : ι → MvPolynomial ι K) (x : ι → K)
    (hz : ∀ i, eval x (f i) = 0)
    (hj : (Matrix.of fun i j => eval x (pderiv j (f i))).det ≠ 0) :
    ∃ u : MvPolynomial ι K, eval x u ≠ 0 ∧
      ∀ p ∈ pointIdeal x, u * p ∈ Ideal.span (Set.range f) := by
  choose g hg hder using fun i => divided_row x (f i)
  let M := Matrix.of g
  let d := fun j => X j - C (x j)
  have he : M *ᵥ d = f := by
    funext i
    change (∑ j, g i j * (X j - C (x j))) = f i
    simpa only [hz,map_zero,sub_zero] using (hg i).symm
  have hdet : eval x M.det ≠ 0 := by
    have he' : (eval x).mapMatrix M = Matrix.of fun i j => eval x (pderiv j (f i)) := by
      ext i j
      exact hder i j
    rwa [RingHom.map_det,he']
  let I := Ideal.span (Set.range f)
  have hm (j : ι) : M.det * d j ∈ I := by
    have had : M.adjugate *ᵥ f = M.det • d := by
      rw [← he, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
    change (M.det • d) j ∈ I
    rw [← had]
    exact I.sum_mem fun i _ => I.mul_mem_left _ (Ideal.subset_span (Set.mem_range_self i))
  refine ⟨M.det,hdet,fun p hp => ?_⟩
  obtain ⟨q,hq,_⟩ := divided_row x p
  rw [show eval x p = 0 from hp,map_zero,sub_zero] at hq
  rw [hq,Finset.mul_sum]
  apply I.sum_mem
  intro j _
  rw [mul_left_comm]
  exact I.mul_mem_left _ (hm j)

theorem simple_isolated_multiplicity (f : ι → MvPolynomial ι K) (x : ι → K)
    (hz : ∀ i, eval x (f i) = 0)
    (hj : (Matrix.of fun i j => eval x (pderiv j (f i))).det ≠ 0) :
    IsIsolatedZero f x ∧ multiplicity f x = 1 := by
  obtain ⟨u,hu,hI⟩ := jacobian_annihilator f x hz hj
  have hi : IsIsolatedZero f x := by
    refine ⟨hz, fun P hP hf hle => le_antisymm hle ?_⟩
    have h : Ideal.span (Set.range f) ≤ P := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact hf i
    intro p hp
    exact (hP.mem_or_mem (h (hI p hp))).resolve_left (fun h' => hu (hle h'))
  refine ⟨hi, ?_⟩
  let q := localReduction f x
  have hu' : IsUnit (q u) :=
    (IsLocalization.map_units (pointRing x) (⟨_,hu⟩ : (pointIdeal x).primeCompl)).map
      (Ideal.Quotient.mk (equationIdeal f x))
  have he : RingHom.ker q = RingHom.ker (aeval (R := K) x) := by
    have hx : RingHom.ker (aeval (R := K) x) = pointIdeal x := by
      ext p
      rw [RingHom.mem_ker,aeval_eq_eval]; rfl
    rw [hx]
    refine le_antisymm (Ideal.le_radical.trans hi.kernel_radical.le) ?_
    intro p hp
    change q p = 0
    rw [← hu'.mul_right_eq_zero,← map_mul]
    exact (localReduction_zero _ _ _).mpr (Ideal.mem_map_of_mem _ (hI p hp))
  have hs : Function.Surjective (aeval (R := K) x) := fun c => ⟨C c,by simp⟩
  let e := (Ideal.quotientKerAlgEquivOfSurjective hi.reduction_surjective).symm.trans
    ((Ideal.quotientEquivAlgOfEq K he).trans (Ideal.quotientKerAlgEquivOfSurjective hs))
  exact e.toLinearEquiv.finrank_eq.trans (Module.finrank_self K)

theorem multiplicity_eq_one {f : ι → MvPolynomial ι K} {x : ι → K}
    (h : IsIsolatedZero f x)
    (hj : (Matrix.of fun i j => eval x (pderiv j (f i))).det ≠ 0) :
    multiplicity f x = 1 :=
  (simple_isolated_multiplicity f x h.1 hj).2

theorem simple_sum_eq_card (f : ι → MvPolynomial ι K) (Z : Finset (ι → K))
    (hz : ∀ x ∈ Z, ∀ i, eval x (f i) = 0)
    (hj : ∀ x ∈ Z, (Matrix.of fun i j => eval x (pderiv j (f i))).det ≠ 0) :
    ∑ x ∈ Z, multiplicity f x = Z.card := by
  simpa only [Finset.sum_const,smul_eq_mul,mul_one] using
    Finset.sum_congr (s₁ := Z) (s₂ := Z) rfl
      (fun x hx => (simple_isolated_multiplicity f x (hz x hx) (hj x hx)).2)

end AlgebraicLifting.Intersection
