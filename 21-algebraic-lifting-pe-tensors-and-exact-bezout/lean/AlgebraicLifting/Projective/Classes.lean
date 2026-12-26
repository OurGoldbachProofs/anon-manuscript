import AlgebraicLifting.Projective.Bezout

/-! # Isolated projective points as classes and the intrinsic Bézout bound -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Projective

open MvPolynomial MixedVolume

open Finset

variable {γ ι β K S : Type} [Field K] [DecidableEq β]

theorem InChart.nonzero [Fintype γ] {t : γ → β} {x a : γ → K}
    (h : InChart t a x) (j : β) : ∃ i, t i = j ∧ x i ≠ 0 := by
  by_contra! hz
  apply h j
  apply sum_eq_zero
  intro i _
  by_cases hi : t i = j
  · rw [hz i hi, mul_zero]
  simp [blockWeight, hi]

variable [Fintype ι] [Fintype β] {τ : ι → β} {d : ι → β → ℕ}
  {f : ι → MvPolynomial (β ⊕ ι) K}

/-- Store a representative and a chart certifying isolation. -/
def IsolatedRepresentative (τ : ι → β) (f : ι → MvPolynomial (β ⊕ ι) K) :=
  {p : (β ⊕ ι → K) × (β ⊕ ι → K) // IsIsolatedIn τ f p.1 p.2}

/-- Equivalence only tests the projective coordinates. -/
def pointRelation (τ : ι → β) (f : ι → MvPolynomial (β ⊕ ι) K) :
    Setoid (IsolatedRepresentative τ f) where
  r p q := Proportional (Sum.elim id τ) p.val.1 q.val.1
  iseqv :=
    { refl p := fun i j _ => mul_comm (p.val.1 i) (p.val.1 j)
      symm := fun h i j he => by rw [mul_comm, ← h i j he, mul_comm]
      trans := fun {p q r} h g => h.trans g q.property.1.nonzero }

abbrev IsolatedPoint (τ : ι → β) (f : ι → MvPolynomial (β ⊕ ι) K) :=
  Quotient (pointRelation τ f)

/-- Descent of the chart length to the space of isolated projective points. -/
def pointLength (hf : ∀ i, BlockHomogeneous (Sum.elim id τ) (d i) (f i)) :
    IsolatedPoint τ f → ℕ :=
  Quotient.lift (fun p => projMultiplicity τ f p.val.1 p.val.2)
    (fun p q h => (change_chart hf h p.property q.property.1).2)

theorem pointLength_out (hf : ∀ i, BlockHomogeneous (Sum.elim id τ) (d i) (f i))
    (p : IsolatedPoint τ f) : pointLength hf p =
      projMultiplicity τ f p.out.val.1 p.out.val.2 :=
  congrArg (pointLength hf) p.out_eq.symm

theorem pointLength_pos (hf : ∀ i, BlockHomogeneous (Sum.elim id τ) (d i) (f i))
    (p : IsolatedPoint τ f) : 0 < pointLength hf p := by
  rw [pointLength_out, projMultiplicity]
  have h := p.out.property.2
  obtain ⟨ρ,_,_⟩ := local_residue h.1
  have _ := h.finite
  exact (Module.finrank_pos_iff_of_free _ _).mpr ρ.toRingHom.domain_nontrivial

theorem pointLength_sum [Fintype S]
    (hf : ∀ i, BlockHomogeneous (Sum.elim id τ) (d i) (f i))
    (p : S → IsolatedPoint τ f) (hp : Function.Injective p) :
    ∑ s, pointLength hf (p s) ≤ multihomCoeff τ d := by
  simp_rw [pointLength_out hf]
  exact projective_family hf (fun s => (p s).out.val.1) (fun s => (p s).out.val.2)
    (fun s => (p s).out.property) (fun _ _ h =>
      hp ((Quotient.out_equiv_out (s := pointRelation τ f)).mp h))

/-- The class set is finite even when the full zero locus has other components. -/
theorem finite_isolated_points (hf : ∀ i, BlockHomogeneous (Sum.elim id τ) (d i) (f i)) :
    Finite (IsolatedPoint τ f) ∧ Nat.card (IsolatedPoint τ f) ≤ multihomCoeff τ d := by
  refine Core.finiteOfFamily _ _ ?_
  intro S _ p hp
  rw [← card_univ, card_eq_sum_ones]
  exact (sum_le_sum (fun s _ => pointLength_pos hf (p s))).trans (pointLength_sum hf p hp)

/-- Any finite subset can be counted, with no choice of representatives in the statement. -/
theorem multiprojective_bezout (hf : ∀ i, BlockHomogeneous (Sum.elim id τ) (d i) (f i))
    (Z : Finset (IsolatedPoint τ f)) :
    ∑ p ∈ Z, pointLength hf p ≤ multihomCoeff τ d := by
  rw [← sum_attach Z (pointLength hf)]
  exact pointLength_sum hf (fun p : Z => p.val) Subtype.val_injective

end AlgebraicLifting.Projective
