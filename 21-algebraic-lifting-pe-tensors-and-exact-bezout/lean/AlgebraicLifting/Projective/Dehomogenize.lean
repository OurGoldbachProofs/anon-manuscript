import AlgebraicLifting.Projective.ProjectiveChart

/-! # Dehomogenization in any combination of standard charts

In each block interchange the distinguished coordinate with the selected
one. Set the latter to one and retain exactly the original free variables. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Projective

open MvPolynomial MixedVolume

variable {ι β K : Type} [Field K] [DecidableEq β] [DecidableEq ι]
  {τ : ι → β} {k : β → β ⊕ ι}

def switch (τ : ι → β) (k : β → β ⊕ ι) (i : β ⊕ ι) :=
  Equiv.swap (.inl (Sum.elim id τ i)) (k (Sum.elim id τ i)) i

theorem switch_label (hk : ∀ j, Sum.elim id τ (k j) = j) (i : β ⊕ ι) :
    Sum.elim id τ (switch τ k i) = Sum.elim id τ i := by
  rw [switch,Equiv.swap_apply_def]
  split
  · exact hk _
  split
  · rfl
  rfl

theorem switch_twice (hk : ∀ j, Sum.elim id τ (k j) = j) (i : β ⊕ ι) :
    switch τ k (switch τ k i) = i := by
  rw [switch, switch_label hk]
  exact Equiv.swap_apply_self _ _ _

theorem switch_inl (τ : ι → β) (k : β → β ⊕ ι) (j : β) :
    switch τ k (.inl j) = k j := Equiv.swap_apply_left _ _

def freePart (τ : ι → β) (k : β → β ⊕ ι) (x : β ⊕ ι → K) (i : ι) :=
  x (switch τ k (.inr i))

/-- Replace the selected coordinates by one and reindex the others. -/
def dehom (τ : ι → β) (k : β → β ⊕ ι) :
    MvPolynomial (β ⊕ ι) K →ₐ[K] MvPolynomial ι K :=
  aeval (fun i => Sum.elim (fun _ => 1) X (switch τ k i))

def insertFree (τ : ι → β) (k : β → β ⊕ ι) :
    MvPolynomial ι K →ₐ[K] MvPolynomial (β ⊕ ι) K :=
  aeval (fun i => X (switch τ k (.inr i)))

theorem dehom_X (hk : ∀ j, Sum.elim id τ (k j) = j) (j : β) :
    dehom (K := K) τ k (X (k j)) = 1 := by
  rw [← switch_inl τ k j, dehom, aeval_X, switch_twice hk]
  rfl

theorem dehom_insertFree (hk : ∀ j, Sum.elim id τ (k j) = j) (p : MvPolynomial ι K) :
    dehom τ k (insertFree τ k p) = p := by
  have he : (dehom (K := K) τ k).comp (insertFree τ k) = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, insertFree, aeval_X, dehom, aeval_X, switch_twice hk]
    rfl
  exact DFunLike.congr_fun he p

theorem insertFree_dehom {R : Type} [CommRing R] [Algebra K R]
    (hk : ∀ j, Sum.elim id τ (k j) = j)
    (φ : MvPolynomial (β ⊕ ι) K →ₐ[K] R) (hφ : ∀ j, φ (X (k j)) = 1)
    (p : MvPolynomial (β ⊕ ι) K) : φ (insertFree τ k (dehom τ k p)) = φ p := by
  have he : (φ.comp (insertFree τ k)).comp (dehom τ k) = φ := by
    apply MvPolynomial.algHom_ext
    intro i
    obtain ⟨l,rfl⟩ : ∃ l, i = switch τ k l := ⟨_,(switch_twice hk i).symm⟩
    cases l with
    | inl j =>
      rw [switch_inl, AlgHom.comp_apply, dehom_X hk, map_one, hφ]
    | inr i =>
      rw [AlgHom.comp_apply, dehom, aeval_X, switch_twice hk]
      change φ (insertFree τ k (X i)) = _
      rw [insertFree, aeval_X]
  exact DFunLike.congr_fun he p

theorem eval_insertFree (τ : ι → β) (k : β → β ⊕ ι) (x : β ⊕ ι → K)
    (p : MvPolynomial ι K) :
    eval x (insertFree τ k p) = eval (freePart τ k x) p := by
  have he : (aeval (R := K) x).comp (insertFree τ k) = aeval (freePart τ k x) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, insertFree, aeval_X, aeval_X, aeval_X]
    rfl
  simpa only [AlgHom.comp_apply, aeval_eq_eval] using DFunLike.congr_fun he p

theorem eval_dehom (hk : ∀ j, Sum.elim id τ (k j) = j) {x : β ⊕ ι → K}
    (hx : ∀ j, x (k j) = 1) (p : MvPolynomial (β ⊕ ι) K) :
    eval (freePart τ k x) (dehom τ k p) = eval x p := by
  rw [← eval_insertFree]
  simpa only [aeval_eq_eval] using insertFree_dehom hk (aeval (R := K) x)
    (fun j => by rw [aeval_X, hx]) p

variable [Fintype ι] [Fintype β]

theorem standard_form (hk : ∀ j, Sum.elim id τ (k j) = j) (j : β) :
    blockForm (Sum.elim id τ) (standardForm (K := K) (Sum.elim id τ) k) j = X (k j) := by
  rw [blockForm, Finset.sum_eq_single (k j)]
  · simp [blockWeight,hk,standardForm]
  · intro i _ hi
    by_cases he : Sum.elim id τ i = j
    · simp [standardForm, he, hi]
    simp [blockWeight, he]
  · simp

theorem normal_coordinate (hk : ∀ j, Sum.elim id τ (k j) = j) {x : β ⊕ ι → K}
    (hx : ∀ j, x (k j) ≠ 0) (j : β) :
    normalize (Sum.elim id τ) (standardForm (Sum.elim id τ) k) x (k j) = 1 := by
  rw [normalize, rescale, hk, standardSum hk, inv_mul_cancel₀ (hx j)]

end AlgebraicLifting.Projective
