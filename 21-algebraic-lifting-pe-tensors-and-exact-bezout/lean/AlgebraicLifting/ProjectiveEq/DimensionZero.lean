import AlgebraicLifting.ProjectiveEq.Pole

/-! Every projective solution is isolated if and only if the full locus is finite. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.ProjectiveEq

open MvPolynomial MixedVolume Projective IntermediateField

variable {ι β K : Type} [Field K] [IsAlgClosed K]
  [Fintype ι] [Fintype β] [DecidableEq β]
  {τ : ι → β} {f : ι → MvPolynomial (β ⊕ ι) K} {d : ι → β → ℕ}
  {a b x : β ⊕ ι → K}

theorem Covers.isolated (ha : Covers τ f a)
    (hf : ∀ i, BlockHomogeneous (Sum.elim id τ) (d i) (f i))
    (hz : ∀ i, eval x (chartRows (Sum.elim id τ) f a i) = 0) :
    IsIsolatedZero (chartRows (Sum.elim id τ) f a) x := by
  refine isolated_of_generic _ _ hz ?_
  intro E _ _ y hgen hy _
  let T := adjoin K (Set.range y)
  have ht : Algebra.IsAlgebraic K T := by
    apply (isAlgebraic_adjoin_iff_isAlgebraic K E).mpr
    rintro _ ⟨j,rfl⟩
    exact ha.algebraic hf y hy j
  refine ⟨fun z => ?_⟩
  have hz' : z ∈ T := by rw [show T = ⊤ from hgen]; exact Set.mem_univ _
  exact (ht.isAlgebraic (⟨z,hz'⟩ : T)).algebraMap

theorem Covers.chart_finite (ha : Covers τ f a)
    (hf : ∀ i, BlockHomogeneous (Sum.elim id τ) (d i) (f i)) :
    {x | ∀ i, eval x (chartRows (Sum.elim id τ) f a i) = 0}.Finite := by
  refine Set.Finite.of_injOn (f := pointIdeal) ?_ point_injective.injOn
    (Ideal.finite_minimalPrimes_of_isNoetherianRing _
      (Ideal.span (Set.range (chartRows (Sum.elim id τ) f a))))
  exact fun _ hx => (isolated_iff_minimalPrime _ _).mp (ha.isolated hf hx)

theorem Covers.finite (ha : Covers τ f a)
    (hf : ∀ i, BlockHomogeneous (Sum.elim id τ) (d i) (f i)) : Finite (ZeroLocus τ f) :=
  finite_of_chart hf ha (ha.chart_finite hf)

theorem finite_iff_chart (hf : ∀ i, BlockHomogeneous (Sum.elim id τ) (d i) (f i)) :
    Finite (ZeroLocus τ f) ↔ ∃ a, Covers τ f a :=
  ⟨chart_of_finite,fun ⟨_,ha⟩ => ha.finite hf⟩

theorem isolated_of_finite (hf : ∀ i, BlockHomogeneous (Sum.elim id τ) (d i) (f i))
    (h : Finite (ZeroLocus τ f)) (hx : IsProjectiveZero τ f x)
    (hb : InChart (Sum.elim id τ) b x) : IsIsolatedIn τ f x b := by
  obtain ⟨a,ha⟩ := chart_of_finite h
  have hi : IsIsolatedIn τ f x a := ⟨ha _ hx,ha.isolated hf (normalize_zero hf (ha _ hx) hx)⟩
  exact (change_chart hf (fun i j _ => mul_comm (x i) (x j)) hi hb).1

omit [IsAlgClosed K] in
theorem zero_of_isolated (hf : ∀ i, BlockHomogeneous (Sum.elim id τ) (d i) (f i))
    (hx : IsIsolatedIn τ f x a) : IsProjectiveZero τ f x := by
  refine ⟨hx.1.nonzero, fun i => ?_⟩
  have hz : eval (Projective.normalize (Sum.elim id τ) a x) (f i) = 0 := hx.2.1 (.inr i)
  rw [Projective.normalize,(hf i).eval_rescale] at hz
  exact (mul_eq_zero.mp hz).resolve_left (Finset.prod_ne_zero_iff.mpr
    fun j _ => pow_ne_zero _ (inv_ne_zero (hx.1 j)))

omit [IsAlgClosed K] in
def forget (hf : ∀ i, BlockHomogeneous (Sum.elim id τ) (d i) (f i)) :
    IsolatedPoint τ f → ZeroLocus τ f :=
  Quotient.map (fun p => ⟨p.val.1,zero_of_isolated hf p.property⟩) (fun _ _ h => h)

omit [IsAlgClosed K] in
theorem forget_injective (hf : ∀ i, BlockHomogeneous (Sum.elim id τ) (d i) (f i)) :
    Function.Injective (forget hf) := by
  intro p q
  induction p using Quotient.inductionOn with
  | _ p =>
    induction q using Quotient.inductionOn with
    | _ q =>
      intro he
      exact Quotient.sound (Quotient.exact (s := zeroRelation τ f) he)

omit [IsAlgClosed K] in
theorem forget_surjective (hf : ∀ i, BlockHomogeneous (Sum.elim id τ) (d i) (f i))
    (hi : ∀ x, IsProjectiveZero τ f x → ∃ a, IsIsolatedIn τ f x a) :
    Function.Surjective (forget hf) := by
  intro p
  induction p using Quotient.inductionOn with
  | _ p =>
    obtain ⟨a,ha⟩ := hi p.val p.property
    exact ⟨Quotient.mk _ ⟨(p.val,a),ha⟩,rfl⟩

theorem finite_iff_isolated (hf : ∀ i, BlockHomogeneous (Sum.elim id τ) (d i) (f i)) :
    Finite (ZeroLocus τ f) ↔ ∀ x, IsProjectiveZero τ f x → ∃ a, IsIsolatedIn τ f x a := by
  constructor
  · intro h x hx
    obtain ⟨a,ha⟩ := chart_of_finite h
    exact ⟨a, isolated_of_finite hf h hx (ha _ hx)⟩
  intro hi
  have := (finite_isolated_points hf).1
  exact Finite.of_surjective _ (forget_surjective hf hi)

def isolatedEquiv (hf : ∀ i, BlockHomogeneous (Sum.elim id τ) (d i) (f i))
    (h : Finite (ZeroLocus τ f)) : IsolatedPoint τ f ≃ ZeroLocus τ f :=
  Equiv.ofBijective (forget hf)
    ⟨forget_injective hf,forget_surjective hf ((finite_iff_isolated hf).mp h)⟩

end AlgebraicLifting.ProjectiveEq
