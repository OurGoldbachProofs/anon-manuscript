import AlgebraicLifting.Projective.Classes

/-! The full zero locus, including points on positive-dimensional components. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.ProjectiveEq

open MvPolynomial MixedVolume Projective

variable {ι β γ K : Type} [Field K]

def IsProjectiveZero (τ : ι → β) (f : ι → MvPolynomial (β ⊕ ι) K) (x : β ⊕ ι → K) : Prop :=
  (∀ j, ∃ i, Sum.elim id τ i = j ∧ x i ≠ 0) ∧ ∀ i, eval x (f i) = 0

abbrev ZeroRepresentative (τ : ι → β) (f : ι → MvPolynomial (β ⊕ ι) K) :=
  {x : β ⊕ ι → K // IsProjectiveZero τ f x}

def zeroRelation (τ : ι → β) (f : ι → MvPolynomial (β ⊕ ι) K) :
    Setoid (ZeroRepresentative τ f) where
  r p q := Proportional (Sum.elim id τ) p.val q.val
  iseqv :=
    { refl p := fun i k _ => mul_comm (p.val i) (p.val k)
      symm := fun h i k e => by rw [mul_comm, ← h i k e, mul_comm]
      trans := fun {p q r} h g => h.trans g q.property.1 }

abbrev ZeroLocus (τ : ι → β) (f : ι → MvPolynomial (β ⊕ ι) K) :=
  Quotient (zeroRelation τ f)

variable [Fintype ι] [Fintype β] [DecidableEq β]
  {τ : ι → β} {f : ι → MvPolynomial (β ⊕ ι) K} {d : ι → β → ℕ}
  {a x y : β ⊕ ι → K}

/-- The chart contains every solution, including any non-isolated one. -/
def Covers (τ : ι → β) (f : ι → MvPolynomial (β ⊕ ι) K) (a : β ⊕ ι → K) : Prop :=
  ∀ x, IsProjectiveZero τ f x → InChart (Sum.elim id τ) a x

theorem chart_of_finite [Infinite K] (h : Finite (ZeroLocus τ f)) :
    ∃ a, Covers τ f a := by
  classical
  let := Fintype.ofFinite (ZeroLocus τ f)
  obtain ⟨a,ha⟩ := avoidHyperplanes (Sum.elim id τ)
    (fun p : ZeroLocus τ f => p.out.val) (fun p => p.out.property.1)
  refine ⟨a, fun x hx j => ?_⟩
  let p : ZeroLocus τ f := Quotient.mk _ ⟨x,hx⟩
  have he : Proportional (Sum.elim id τ) p.out.val x := Quotient.exact p.out_eq
  obtain ⟨i,hi,hn⟩ := hx.1 j
  intro hz
  have hv := proportional_form he a i
  rw [hi,hz,zero_mul] at hv
  exact mul_ne_zero (ha p j) hn hv.symm

theorem normalized_eq (hx : ∀ j, chartSum (Sum.elim id τ) a x j = 1)
    (hy : ∀ j, chartSum (Sum.elim id τ) a y j = 1)
    (h : Proportional (Sum.elim id τ) x y) : x = y := by
  funext i
  simpa only [hx,hy,one_mul] using proportional_form h a i

theorem normalize_self (hx : ∀ j, chartSum (Sum.elim id τ) a x j = 1) :
    normalize (Sum.elim id τ) a x = x := by
  ext i
  simp [Projective.normalize,rescale,hx]

theorem chart_normal (hz : ∀ k, eval x (chartRows (Sum.elim id τ) f a k) = 0) (j : β) :
    chartSum (Sum.elim id τ) a x j = 1 := by
  have hj : eval x (blockForm (Sum.elim id τ) a j - 1) = 0 := hz (.inl j)
  rwa [map_sub,eval_blockForm,map_one,sub_eq_zero] at hj

theorem of_chart (hz : ∀ k, eval x (chartRows (Sum.elim id τ) f a k) = 0) :
    IsProjectiveZero τ f x := ⟨admissible (chart_normal hz), fun i => hz (.inr i)⟩

theorem normalize_zero (hf : ∀ i, BlockHomogeneous (Sum.elim id τ) (d i) (f i))
    (ha : InChart (Sum.elim id τ) a x) (hx : IsProjectiveZero τ f x) :
    ∀ k, eval (normalize (Sum.elim id τ) a x) (chartRows (Sum.elim id τ) f a k) = 0 := by
  apply chart_zero (chart_normalize _ _ _ ha)
  intro i
  rw [(hf i).eval_rescale,hx.2,mul_zero]

theorem finite_of_chart (hf : ∀ i, BlockHomogeneous (Sum.elim id τ) (d i) (f i))
    (ha : Covers τ f a)
    (h : {x | ∀ k, eval x (chartRows (Sum.elim id τ) f a k) = 0}.Finite) :
    Finite (ZeroLocus τ f) := by
  let s := {x | ∀ k, eval x (chartRows (Sum.elim id τ) f a k) = 0}
  let y (p : ZeroLocus τ f) : s := ⟨normalize (Sum.elim id τ) a p.out.val,
    normalize_zero hf (ha _ p.out.property) p.out.property⟩
  have hi : Function.Injective y := by
    intro p q he
    apply (Quotient.out_equiv_out (s := zeroRelation τ f)).mp
    exact proportional_of_normalize_eq (ha _ p.out.property)
      (ha _ q.out.property) (congrArg Subtype.val he)
  let : Finite s := h
  exact Finite.of_injective y hi

end AlgebraicLifting.ProjectiveEq
