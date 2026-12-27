import ListEdgeColoringPfaffianAndBurnsideSystems.LecPathEven
import ListEdgeColoringPfaffianAndBurnsideSystems.LecPathSwap
import Mathlib.Data.Nat.Prime.Factorial

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Path


variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

variable (e : Option (I × Bool) ≃ Fin p)

omit [DecidableEq I] in
include e in
theorem factorial_ne_zero : ((Fintype.card I).factorial : ZMod p) ≠ 0 := by
  have hc := card_layers e
  rw [Ne, ZMod.natCast_eq_zero_iff, (Fact.out : Nat.Prime p).dvd_factorial]
  omega

theorem exact_sum {x : I → ZMod p} (hx : Valid x) :
    (∑ y : I → ZMod p, term e y) = ((Fintype.card I).factorial : ZMod p) * term e x := by
  let f : Equiv.Perm I → I → ZMod p := fun σ => x ∘ σ
  have hf : Function.Injective f := by
    intro σ τ h
    exact Equiv.ext fun i => hx.injective (congrFun h i)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) (f := term e) ?_,
    Finset.sum_image hf.injOn]
  · simp only [f, term_swap, Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]
  intro y _ hy
  by_contra hn
  obtain ⟨σ,hσ⟩ := hx.relabel e ((term_valid e y).mp hn)
  exact hy (Finset.mem_image.mpr ⟨σ,Finset.mem_univ _,hσ.symm⟩)

/-- The complete Vandermonde at unit differences is supported on one free
orbit. Permuting its pairs has even sign, and the orbit size is prime to p. -/
theorem path_sum_ne_zero :
    (∑ x : I → ZMod p, (Matrix.vandermonde (Delta.col 1 x ∘ e.symm)).det) ≠ 0 := by
  change (∑ x : I → ZMod p, term e x) ≠ 0
  rw [exact_sum e (evens_valid e)]
  exact mul_ne_zero (factorial_ne_zero e) ((term_valid e _).mpr (evens_valid e))

theorem sum_ne_zero_iff (d : I → ZMod p) :
    (∑ x : I → ZMod p, (Matrix.vandermonde (Delta.col d x ∘ e.symm)).det) ≠ 0 ↔
      ∀ i, d i ≠ 0 := by
  rw [Delta.sum_vandermonde, mul_ne_zero_iff, Finset.prod_ne_zero_iff]
  simp [path_sum_ne_zero e]

end Lec.Path

