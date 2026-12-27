import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CentralSimpleAlgebrasAndCubics
namespace Albert

/-!
Polynomial descent for the orthogonal sum of a constant form and a form
multiplied by the indeterminate. No valuation or order on the function field is needed.
-/

open Polynomial
open scoped Polynomial
noncomputable section

variable {I J K : Type*} [Fintype I] [Fintype J] [Field K]

def diag {R : Type*} [CommRing R] (a f : I → R) : R := ∑ i, a i * f i ^ 2

def Anis (a : I → K) : Prop := ∀ f : I → K, diag a f = 0 → ∀ i, f i = 0

theorem diag_hom {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a f : I → R) :
    φ (diag a f) = diag (fun i => φ (a i)) (fun i => φ (f i)) := by
  simp [diag]

theorem diag_scale {R : Type*} [CommRing R] (a f : I → R) (r : R) :
    diag a (fun i => r * f i) = r ^ 2 * diag a f := by
  simp only [diag, Finset.mul_sum, mul_pow]
  apply Finset.sum_congr rfl
  intro i _
  ring

variable {a : I → K} {b : J → K} {f : I → K[X]} {g : J → K[X]}

theorem peel (ha : Anis a)
    (e : diag (fun i => C (a i)) f + X * diag (fun j => C (b j)) g = 0) :
    ∃ u : I → K[X], (∀ i, f i = X * u i) ∧
      diag (fun j => C (b j)) g + X * diag (fun i => C (a i)) u = 0 := by
  have he := congrArg (evalRingHom (0 : K)) e
  simp only [map_add, map_mul, diag_hom, coe_evalRingHom, eval_C, eval_X,
    zero_mul, add_zero, eval_zero] at he
  have div (i : I) : X ∣ f i := X_dvd_iff.mpr (by
    rw [coeff_zero_eq_eval_zero]
    exact ha _ he i)
  choose u hu using div
  refine ⟨u,hu,?_⟩
  rw [funext hu, diag_scale] at e
  apply mul_left_cancel₀ (X_ne_zero (R := K))
  rw [mul_zero]
  linear_combination e

theorem powers (ha : Anis a) (hb : Anis b)
    (e : diag (fun i => C (a i)) f + X * diag (fun j => C (b j)) g = 0)
    (n : ℕ) : (∀ i, X ^ n ∣ f i) ∧ (∀ j, X ^ n ∣ g j) := by
  induction n generalizing f g with
  | zero => simp
  | succ n ih =>
    obtain ⟨u,hu,eu⟩ := peel ha e
    obtain ⟨v,hv,ev⟩ := peel hb eu
    obtain ⟨fu,gv⟩ := ih ev
    constructor
    · intro i
      rw [pow_succ', hu]
      exact mul_dvd_mul_left _ (fu i)
    · intro j
      rw [pow_succ', hv]
      exact mul_dvd_mul_left _ (gv j)

theorem polynomial_descent (ha : Anis a) (hb : Anis b)
    (e : diag (fun i => C (a i)) f + X * diag (fun j => C (b j)) g = 0) :
    (∀ i, f i = 0) ∧ (∀ j, g j = 0) := by
  have test (p : K[X]) (h : ∀ n : ℕ, X ^ n ∣ p) : p = 0 := by
    by_contra hn
    have he := natDegree_le_of_dvd (h (p.natDegree + 1)) hn
    rw [natDegree_X_pow] at he
    exact (Nat.lt_succ_self _).not_ge he
  exact ⟨fun i => test _ (fun n => (powers ha hb e n).1 i),
    fun j => test _ (fun n => (powers ha hb e n).2 j)⟩

theorem rational_descent (ha : Anis a) (hb : Anis b)
    (u : I → RatFunc K) (v : J → RatFunc K)
    (e : diag (fun i => RatFunc.C (a i)) u +
      RatFunc.X * diag (fun j => RatFunc.C (b j)) v = 0) :
    (∀ i, u i = 0) ∧ (∀ j, v j = 0) := by
  let φ := algebraMap K[X] (RatFunc K)
  obtain ⟨⟨r,hr⟩,hr'⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors K[X]) (Sum.elim u v)
  have hrne := RatFunc.algebraMap_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp hr)
  have hf (i : I) : ∃ y : K[X], φ y = φ r * u i := by
    rw [← Algebra.smul_def]
    exact hr' (Sum.inl i)
  have hg (j : J) : ∃ y : K[X], φ y = φ r * v j := by
    rw [← Algebra.smul_def]
    exact hr' (Sum.inr j)
  choose f ef using hf
  choose g eg using hg
  have hp : diag (fun i => C (a i)) f + X * diag (fun j => C (b j)) g = 0 := by
    apply RatFunc.algebraMap_injective K
    rw [map_add, map_mul, diag_hom, diag_hom, map_zero, RatFunc.algebraMap_X]
    have mapC (x : K) : φ (C x) = RatFunc.C x := RatFunc.algebraMap_C x
    simp only [mapC, show algebraMap K[X] (RatFunc K) = φ from rfl,
      ef, eg, diag_scale]
    linear_combination φ r ^ 2 * e
  obtain ⟨ff,gg⟩ := polynomial_descent ha hb hp
  constructor
  · intro i
    exact (mul_eq_zero.mp ((ef i).symm.trans (by rw [ff, map_zero]))).resolve_left hrne
  · intro j
    exact (mul_eq_zero.mp ((eg j).symm.trans (by rw [gg, map_zero]))).resolve_left hrne

end

end Albert
end CentralSimpleAlgebrasAndCubics

