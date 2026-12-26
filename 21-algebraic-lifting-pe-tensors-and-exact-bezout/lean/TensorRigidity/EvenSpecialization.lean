import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.Lemmas

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TensorRigidity.EvenSpecialization
open Polynomial

variable {K ι : Type} [Field K]

theorem grid_hit [Fintype ι] {f : K[X]} (hne : f ≠ 0) (a : ι → K) (ha : Function.Injective a)
    (hd : f.natDegree < Fintype.card ι) : ∃ i, f.eval (a i) ≠ 0 := by
  by_contra! he
  exact hne (eq_zero_of_natDegree_lt_card_of_eval_eq_zero f ha he hd)

theorem squares_injective (htwo : (2 : K) = 0) (a : ι → K)
    (ha : Function.Injective a) : Function.Injective (fun i => a i ^ 2) := by
  intro i j hij
  apply ha
  apply sub_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [sub_sq, htwo, zero_mul, zero_mul, sub_zero, show a i ^ 2 = a j ^ 2 from hij,
    ← two_mul, htwo, zero_mul]

theorem even_grid_hit [Fintype ι] (a : ι → K) (ha : Function.Injective a)
    (htwo : (2 : K) = 0) {g f : K[X]} (he : f = g.comp (X ^ 2))
    (hne : f ≠ 0) (hd : f.natDegree < 2 * Fintype.card ι) :
    ∃ i, f.eval (a i) ≠ 0 := by
  subst f
  have hg : g ≠ 0 := by
    intro hz
    exact hne (by simp [hz])
  rw [natDegree_comp, natDegree_X_pow] at hd
  have hb : g.natDegree < Fintype.card ι := by omega
  obtain ⟨i, hi⟩ := grid_hit hg _ (squares_injective htwo a ha) hb
  exact ⟨i, by simpa [eval_comp] using hi⟩

theorem four_values (a : Fin 4 → K) (ha : Function.Injective a)
    (htwo : (2 : K) = 0) {g f : K[X]} (he : f = g.comp (X ^ 2))
    (hne : f ≠ 0) (hd : f.natDegree ≤ 7) : ∃ i, f.eval (a i) ≠ 0 := by
  apply even_grid_hit a ha htwo he hne
  rw [Fintype.card_fin]
  omega

theorem subcritical [Fintype ι] (a : ι → K) (ha : Function.Injective a)
    {f : K[X]} (hd : f.natDegree < Fintype.card ι) :
    (∀ i, f.eval (a i) = 0) ↔ f = 0 := by
  exact ⟨fun h => eq_zero_of_natDegree_lt_card_of_eval_eq_zero f ha h hd,
    fun h _ => by simp [h]⟩

theorem step_preserves_max [Fintype ι] {Ω : Type} (rank : Ω → ℕ) (point : ι → Ω)
    (a : ι → K) (ha : Function.Injective a) (htwo : (2 : K) = 0)
    (r : ℕ) (hupper : ∀ i, rank (point i) ≤ r)
    {g f : K[X]} (he : f = g.comp (X ^ 2)) (hne : f ≠ 0)
    (hd : f.natDegree < 2 * Fintype.card ι)
    (minor : ∀ i, f.eval (a i) ≠ 0 → r ≤ rank (point i)) :
    ∃ i, rank (point i) = r := by
  obtain ⟨i, hi⟩ := even_grid_hit a ha htwo he hne hd
  exact ⟨i, le_antisymm (hupper i) (minor i hi)⟩

end TensorRigidity.EvenSpecialization
