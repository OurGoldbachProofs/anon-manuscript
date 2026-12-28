import BostonMarkinMinimalRamificationLifting.BmrGrid

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

open MvPolynomial

variable {σ K F : Type} [Field K] [Field F] [Fintype F]

def frobeniusWall (K : Type) [Field K] (i : σ) (q : ℕ) : MvPolynomial σ K :=
  X i ^ q - X i

theorem wall_degree (i : σ) {q : ℕ} (hq : 1 < q) :
    (frobeniusWall K i q).degreeOf i = q := by
  unfold frobeniusWall
  rw [sub_eq_add_neg, degreeOf_add_eq_of_degreeOf_lt, degreeOf_X_self_pow]
  rwa [degreeOf_neg, degreeOf_X_self, degreeOf_X_self_pow]

theorem wall_nonzero (i : σ) {q : ℕ} (hq : 1 < q) : frobeniusWall K i q ≠ 0 := by
  intro hz
  have h := wall_degree (K := K) i hq
  rw [hz,degreeOf_zero] at h
  omega

theorem wall_vanishes (i : σ) (e : F →+* K) (a : σ → F) :
    eval (e ∘ a) (frobeniusWall K i (Fintype.card F)) = 0 := by
  simp only [frobeniusWall, map_sub, map_pow, eval_X, Function.comp_apply]
  rw [
    ← map_pow, FiniteField.pow_card, sub_self]

theorem sharp_failure (i : σ) (e : F →+* K) {D : ℕ} (h : Fintype.card F ≤ D) :
    ∃ P : MvPolynomial σ K, P ≠ 0 ∧ P.degreeOf i ≤ D ∧
      ∀ a : σ → F, eval (e ∘ a) P = 0 := by
  have hq := Fintype.one_lt_card (α := F)
  exact ⟨_,wall_nonzero i hq, (wall_degree i hq).le.trans h, wall_vanishes i e⟩

end BostonMarkinMinimalRamificationLifting

end
