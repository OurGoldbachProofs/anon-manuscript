import LabuteMildnessAndTameGaloisSystems.LmtDegreeBox

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {σ K F : Type} [Field K] [Field F] [Fintype F]

def boundaryPoly (K : Type) [Field K] (i : σ) (q : ℕ) : MvPolynomial σ K :=
  MvPolynomial.X i ^ q - MvPolynomial.X i

theorem wall_degree (i : σ) {q : ℕ} (hq : 1 < q) :
    (boundaryPoly K i q).degreeOf i = q := by
  unfold boundaryPoly
  rw [sub_eq_add_neg, MvPolynomial.degreeOf_add_eq_of_degreeOf_lt, MvPolynomial.degreeOf_X_self_pow]
  rwa [MvPolynomial.degreeOf_neg, MvPolynomial.degreeOf_X_self, MvPolynomial.degreeOf_X_self_pow]

theorem wall_nonzero (i : σ) {q : ℕ} (hq : 1 < q) : boundaryPoly K i q ≠ 0 := by
  intro hz
  have h := wall_degree (K := K) i hq
  rw [hz,MvPolynomial.degreeOf_zero] at h
  omega

theorem wall_vanishes (i : σ) (e : F →+* K) (a : σ → F) :
    MvPolynomial.eval (e ∘ a) (boundaryPoly K i (Fintype.card F)) = 0 := by
  simp only [boundaryPoly, map_sub, map_pow, MvPolynomial.eval_X, Function.comp_apply]
  rw [
    ← map_pow, FiniteField.pow_card, sub_self]

theorem sharp_failure (i : σ) (e : F →+* K) {D : ℕ} (h : Fintype.card F ≤ D) :
    ∃ P : MvPolynomial σ K, P ≠ 0 ∧ P.degreeOf i ≤ D ∧
      ∀ a : σ → F, MvPolynomial.eval (e ∘ a) P = 0 := by
  have hq := Fintype.one_lt_card (α := F)
  exact ⟨_,wall_nonzero i hq, (wall_degree i hq).le.trans h, wall_vanishes i e⟩

end LabuteMildnessAndTameGaloisSystems

end
