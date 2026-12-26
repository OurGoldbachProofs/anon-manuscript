import AlgebraicLifting.Projective.Dehomogenize
import AlgebraicLifting.Projective.Bezout

/-! # Equivalence with the ordinary affine chart on exactly the free coordinates -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Projective

open MvPolynomial MixedVolume

variable {ι β K : Type} [Field K] [Fintype β] [Fintype ι] [DecidableEq β] [DecidableEq ι]
  {τ : ι → β} {k : β → β ⊕ ι} {x : β ⊕ ι → K}
  {f : ι → MvPolynomial (β ⊕ ι) K}

abbrev standardRows (τ : ι → β) (k : β → β ⊕ ι) (f : ι → MvPolynomial (β ⊕ ι) K) :=
  chartRows (Sum.elim id τ) f (standardForm (Sum.elim id τ) k)

abbrev affineRows (τ : ι → β) (k : β → β ⊕ ι) (f : ι → MvPolynomial (β ⊕ ι) K) :=
  fun i => dehom τ k (f i)

/-- Setting normalized coordinates to one in the polynomial ring and
adjoining equations fixing them to one give isomorphic local algebras. -/
theorem dehom_local_equiv (hk : ∀ j, Sum.elim id τ (k j) = j) (hx : ∀ j, x (k j) = 1)
    (f : ι → MvPolynomial (β ⊕ ι) K) :
    Nonempty (localIntersection (standardRows τ k f) x ≃ₐ[K]
      localIntersection (affineRows τ k f) (freePart τ k x)) := by
  let F := standardRows τ k f
  let G := affineRows τ k f
  let y := freePart τ k x
  let q := localReduction F x
  let r := localReduction G y
  have hq (j) : q (X (k j)) = 1 := by
    rw [← standard_form hk]
    exact reduced_form _ _ _ _ _
  have h₁ (p) (hp : eval x p ≠ 0) : IsUnit ((r.comp (dehom τ k)) p) := by
    exact local_unit G (x := y) (b := dehom τ k p) (by unfold y; rwa [eval_dehom hk hx])
  have h₂ (i) : (r.comp (dehom τ k)) (F i) = 0 := by
    cases i with
    | inl j =>
      change r (dehom τ k (blockForm (Sum.elim id τ) (standardForm (Sum.elim id τ) k) j - 1)) = 0
      rw [standard_form hk, map_sub, dehom_X hk, map_one, sub_self, map_zero]
    | inr i => exact local_row G y i
  obtain ⟨φ,hφ⟩ := local_lift (f := F) (x := x) (R := localIntersection G y)
    (r.comp (dehom τ k)) h₁ h₂
  have h₃ (p) (hp : eval y p ≠ 0) : IsUnit ((q.comp (insertFree τ k)) p) :=
    local_unit F (x := x) (b := insertFree τ k p) (by rw [eval_insertFree]; exact hp)
  have h₄ (i) : (q.comp (insertFree τ k)) (G i) = 0 := by
    change q (insertFree τ k (dehom τ k (f i))) = 0
    rw [insertFree_dehom (R := localIntersection F x) hk q hq]
    exact local_row F x (.inr i)
  obtain ⟨ψ,hψ⟩ := local_lift (f := G) (x := y) (R := localIntersection F x)
    (q.comp (insertFree τ k)) h₃ h₄
  refine ⟨AlgEquiv.ofAlgHom φ ψ ?_ ?_⟩
  · refine local_ext (f := G) (x := y) (R := localIntersection G y)
      (φ := φ.comp ψ) (ψ := AlgHom.id _ _) ?_
    intro i
    rw [AlgHom.comp_apply, hψ, AlgHom.comp_apply]
    exact (hφ _).trans (congrArg r (dehom_insertFree hk (X i)))
  · refine local_ext (f := F) (x := x) (R := localIntersection F x)
      (φ := ψ.comp φ) (ψ := AlgHom.id _ _) ?_
    intro i
    rw [AlgHom.comp_apply, hφ, AlgHom.comp_apply]
    exact (hψ _).trans (insertFree_dehom (R := localIntersection F x) hk q hq (X i))

theorem dehom_isolated_iff (hk : ∀ j, Sum.elim id τ (k j) = j) (hx : ∀ j, x (k j) = 1)
    (f : ι → MvPolynomial (β ⊕ ι) K) :
    IsIsolatedZero (standardRows τ k f) x ↔
      IsIsolatedZero (affineRows τ k f) (freePart τ k x) := by
  obtain ⟨e⟩ := dehom_local_equiv hk hx f
  constructor
  · intro h
    apply isolated_of_embedding h _ e.symm.toAlgHom e.symm.injective
    intro i
    rw [affineRows, eval_dehom hk hx]
    exact h.1 (.inr i)
  intro h
  apply isolated_of_embedding h _ e.toAlgHom e.injective
  apply chart_zero (fun j => (standardSum hk x j).trans (hx j))
  intro i
  rw [← eval_dehom hk hx]
  exact h.1 i

def affineCoordinates (τ : ι → β) (k : β → β ⊕ ι) (x : β ⊕ ι → K) :=
  freePart τ k (normalize (Sum.elim id τ) (standardForm (Sum.elim id τ) k) x)

theorem projMultiplicity_dehom (hk : ∀ j, Sum.elim id τ (k j) = j)
    (hn : ∀ j, x (k j) ≠ 0) (f : ι → MvPolynomial (β ⊕ ι) K) :
    projMultiplicity τ f x (standardForm (Sum.elim id τ) k) =
      multiplicity (affineRows τ k f) (affineCoordinates τ k x) := by
  obtain ⟨e⟩ := dehom_local_equiv hk (normal_coordinate hk hn) f
  exact e.toLinearEquiv.finrank_eq

/-- The local terms here use only the ordinary affine system with exactly
one variable per free coordinate. Every point may choose its own chart. -/
theorem dehomogenized_bezout {S : Type} [Fintype S] {d : ι → β → ℕ}
    (hf : ∀ i, BlockHomogeneous (Sum.elim id τ) (d i) (f i))
    (x : S → β ⊕ ι → K) (k : S → β → β ⊕ ι)
    (hk : ∀ s j, Sum.elim id τ (k s j) = j) (hn : ∀ s j, x s (k s j) ≠ 0)
    (hz : ∀ s, IsIsolatedZero (affineRows τ (k s) f) (affineCoordinates τ (k s) (x s)))
    (hd : ∀ s r, Proportional (Sum.elim id τ) (x s) (x r) → s = r) :
    ∑ s, multiplicity (affineRows τ (k s) f) (affineCoordinates τ (k s) (x s)) ≤
      multihomCoeff τ d := by
  have hi (s) := (dehom_isolated_iff (hk s) (normal_coordinate (hk s) (hn s)) f).mpr (hz s)
  have hb := standard_chart_bezout hf x k hk hn hi hd
  exact (Finset.sum_congr rfl
    (fun s _ => (projMultiplicity_dehom (hk s) (hn s) f).symm)).le.trans hb

end AlgebraicLifting.Projective
