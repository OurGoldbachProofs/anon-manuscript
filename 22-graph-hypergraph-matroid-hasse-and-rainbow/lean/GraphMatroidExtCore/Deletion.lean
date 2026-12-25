import GraphMatroidExtCore.ParityComplexity
import Mathlib.Algebra.CharP.Two

namespace GraphMatroidExt
open Finset

variable {I : Type*} [Fintype I]

theorem symmetricRemainder (a : I → B) (t : I → I → B)
    (symm : ∀ i j, t i j = t j i) (diag : ∀ i, t i i = 0) :
    ∑ j, a j * ∑ k, a k * t j k = 0 := by
  simp_rw [mul_sum]
  rw [← sum_product']
  apply sum_involution (fun z _ => z.swap)
  · rintro ⟨i,j⟩ _
    dsimp
    rw [symm j i, mul_left_comm (a j) (a i), CharTwo.add_self_eq_zero]
  · rintro ⟨i,j⟩ _ h e
    have he : j = i := congrArg Prod.fst e
    subst j
    simp [diag] at h
  · intro z _
    simp
  · intro z _
    simp

/-- For a principal minor containing i, use its singleton-or-edge expansion at i.
The other expansions below are for the minors additionally missing j. -/
theorem twoDeletion (x b F D : B) (a P Q : I → B) (T : I → I → B)
    (symm : ∀ i j, T i j = T j i) (diag : ∀ i, T i i = 0)
    (base : F = (x+b)*D + ∑ j, a j * Q j)
    (step : ∀ j, P j = (x+b)*Q j + ∑ k, a k * T j k) :
    x * F = (1+b)*F + ∑ j, a j * (P j + Q j) := by
  have zero : (1+x+b)*(x+b) = 0 := by
    suffices e : ∀ u v : B, (1+u+v)*(u+v) = 0 from e x b
    decide
  have he : (∑ j, a j * (P j + Q j)) = (1+x+b) * ∑ j, a j * Q j := by
    calc
      _ = ∑ j, ((1+x+b) * (a j * Q j) + a j * ∑ k, a k * T j k) := by
        refine sum_congr rfl fun j _ => ?_
        rw [step]
        ring
      _ = _ := by rw [sum_add_distrib, symmetricRemainder a T symm diag,add_zero, mul_sum]
  rw [he, show (1+x+b) * ∑ j, a j * Q j = (1+x+b) * F by
    rw [base,mul_add, ← mul_assoc,zero,zero_mul,zero_add]]
  rw [show 1+x+b = (1+b)+x by ring, add_mul (1+b) x F, ← add_assoc,CharTwo.add_self_eq_zero,zero_add]

end GraphMatroidExt
