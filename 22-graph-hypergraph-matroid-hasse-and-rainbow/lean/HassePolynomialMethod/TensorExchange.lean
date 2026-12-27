import HassePolynomialMethod.HermiteDivisor
import Mathlib.Algebra.Polynomial.RingDivision

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace HassePolynomialMethod
open Polynomial Finset

variable {R I T A B : Type*} [CommRing R] [Fintype I] [Fintype T]

/-- Scalars indexed by one choice of a row along each axis. -/
def tensor (c : T → R) (L : I → T → A → R) (x : I → A) : R :=
  ∑ t, c t * ∏ i, L i t (x i)

theorem exchange [Nonempty A] (L : I → T → A → R) (U : I → T → B → R)
    (h : ∀ i (u : T → R), (∀ a, ∑ t, u t * L i t a = 0) → ∀ b, ∑ t, u t * U i t b = 0)
    (c : T → R) (z : ∀ x, tensor c L x = 0) : ∀ y, tensor c U y = 0 := by
  classical
  intro y
  have step (s : Finset I) (x : I → A) :
      ∑ t, c t * ∏ i, (if i ∈ s then U i t (y i) else L i t (x i)) = 0 := by
    induction s using Finset.induction_on generalizing x with
    | empty => simpa [tensor] using z x
    | @insert j s hj ih =>
      let u (t : T) := c t * ∏ i ∈ univ.erase j, (if i ∈ s then U i t (y i) else L i t (x i))
      have a0 (a : A) : ∑ t, u t * L j t a = 0 := by
        refine Eq.trans ?_ (ih (Function.update x j a))
        apply sum_congr rfl
        intro t _
        rw [← prod_erase_mul univ _ (mem_univ j), ite_eq_right hj,Function.update_self]
        unfold u
        rw [mul_assoc]
        congr 2
        exact prod_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1]
      refine Eq.trans ?_ (h j u a0 (y j))
      apply sum_congr rfl
      intro t _
      rw [← prod_erase_mul univ _ (mem_univ j), ite_eq_left (mem_insert_self j s)]
      unfold u
      rw [mul_assoc]
      congr 2
      exact prod_congr rfl fun i hi => by simp only [mem_insert,(mem_erase.mp hi).1,false_or]
  obtain ⟨a⟩ := ‹Nonempty A›
  simpa only [tensor,mem_univ,ite_true] using step univ (fun _ => a)

theorem tensor_iff [Nonempty A] [Nonempty B] (L : I → T → A → R) (U : I → T → B → R)
    (h : ∀ i (u : T → R), (∀ a, ∑ t, u t * L i t a = 0) ↔ ∀ b, ∑ t, u t * U i t b = 0)
    (c : T → R) : (∀ x, tensor c L x = 0) ↔ ∀ y, tensor c U y = 0 :=
  ⟨exchange L U (fun i u => (h i u).mp) c,exchange U L (fun i u => (h i u).mpr) c⟩

theorem masked_iff [DecidableEq I] (L : I → T → A → R) (ok : I → A → Prop)
    [∀ i a, Decidable (ok i a)] (c : T → R) :
    (∀ x, tensor c (fun i t a => if ok i a then L i t a else 0) x = 0) ↔
      ∀ x, (∀ i, ok i (x i)) → tensor c L x = 0 := by
  constructor
  · intro h x hx
    simpa [tensor,hx] using h x
  · intro h x
    by_cases hx : ∀ i, ok i (x i)
    · simpa [tensor,hx] using h x hx
    push Not at hx
    obtain ⟨i,hi⟩ := hx
    apply sum_eq_zero
    intro t _
    rw [prod_eq_zero (mem_univ i) (by simp [hi]),mul_zero]

theorem coeff_zero_iff (u : T → R) (P : T → R[X]) :
    (∀ d, ∑ t, u t * (P t).coeff d = 0) ↔ (∑ t, u t • P t) = 0 := by
  constructor
  · intro h
    ext d
    simpa only [← lcoeff_apply,map_sum,map_smul,map_zero,smul_eq_mul] using h d
  · intro h d
    simpa only [map_sum,map_smul,map_zero,smul_eq_mul,lcoeff_apply] using congrArg (lcoeff R d) h
end HassePolynomialMethod
