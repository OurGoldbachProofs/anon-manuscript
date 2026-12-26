import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SelmerDescent.ParityFibre
open Finset
abbrev F := ZMod 2

/-- On each fibre of the four-point evaluation, a word chooses A or B
at each ambiguous quartic. Its total parity is fixed by the determinant. -/
theorem two_places {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : (ι → F) → F) (d : F)
    (homog : ∀ w, c w ≠ 0 → ∑ i, w i = d)
    (zero : ∑ w, c w = 0)
    (w : ι → F) (hw : c w ≠ 0) :
    ∃ v, c v ≠ 0 ∧ ∃ i j, i ≠ j ∧ w i ≠ v i ∧ w j ≠ v j := by
  classical
  obtain ⟨v,hv,hn⟩ : ∃ v, c v ≠ 0 ∧ v ≠ w := by
    by_contra! no
    apply hw
    rw [← zero]
    symm
    exact sum_eq_single_of_mem w (mem_univ _) fun i _ h => by
      by_contra hi
      exact h (no i hi)
  obtain ⟨i,hi⟩ : ∃ i, w i ≠ v i := Function.ne_iff.mp (Ne.symm hn)
  refine ⟨v,hv,i,?_⟩
  by_contra! unique
  have e : ∑ j, (w j - v j) = w i - v i := by
    apply sum_eq_single_of_mem i (mem_univ _)
    exact fun j _ h => sub_eq_zero.mpr (unique j h.symm hi)
  rw [sum_sub_distrib,homog w hw,homog v hv,sub_self] at e
  exact hi (sub_eq_zero.mp e.symm)

/-- A nonzero fibre in exactly two slots is one of the two bracket terms. -/
lemma two_slot (a b c d : F) (z : a+b+c+d=0)
    (h : (a=0 ∧ d=0) ∨ (b=0 ∧ c=0)) :
    (a=d ∧ b=0 ∧ c=0) ∨ (b=c ∧ a=0 ∧ d=0) := by
  exact (by decide : ∀ a b c d : F, a+b+c+d=0 →
    (a=0 ∧ d=0) ∨ (b=0 ∧ c=0) →
    (a=d ∧ b=0 ∧ c=0) ∨ (b=c ∧ a=0 ∧ d=0)) a b c d z h

variable {R : Type} [CommRing R] [CharP R 2]
def A (x y : R) := x^3*y+x*y^3
def B (x y : R) := x^2*y^2

lemma four_values (x y : R) (h : x=0 ∨ y=0 ∨ x^2+x*y+y^2=0) :
    A x y = B x y := by
  rcases h with rfl|rfl|e
  · simp [A,B]
  · simp [A,B]
  · have k : A x y + B x y = x*y*(x^2+x*y+y^2) := by unfold A B; ring
    rw [e,mul_zero] at k
    exact (eq_neg_of_add_eq_zero_left k).trans (CharTwo.neg_eq _)

omit [CharP R 2] in
lemma blocked (x y u v : R) (h : x=0 ∨ y=0) :
    A x y * B u v + B x y * A u v = 0 ∧
    A x y * A u v + B x y * B u v = 0 := by
  rcases h with rfl|rfl <;> simp [A,B]

end SelmerDescent.ParityFibre
