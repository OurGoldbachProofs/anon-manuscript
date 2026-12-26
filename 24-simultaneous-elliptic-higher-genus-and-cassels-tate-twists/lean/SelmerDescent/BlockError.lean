import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SelmerDescent.BlockError

abbrev F := ZMod 2

variable {V : Type} [AddCommGroup V] [Module F V]

lemma cancel (x : V) : x + x = 0 := by
  rw [← two_smul F, show (2 : F) = 0 by decide, zero_smul]

lemma equal {x y : V} (h : x + y = 0) : x = y := by
  exact add_left_cancel (h.trans (cancel x).symm) |>.symm

/-- The lower right entry detects an upper triangular error with zero diagonal.
This works when the entries are themselves rectangular maps. -/
lemma upper (b d : V) (t : F) (hd : d = 0)
    (h : b + t • d + t • d + d = 0) : b = 0 := by
  simpa only [hd, smul_zero, add_zero] using h

/-- B and C have the same scalar diagonal and both lower left blocks
are identities. The lower left block of the error is fixed to zero.
Only the indicated three block equations from the two derivatives are needed. -/
theorem triangular (a b d : V) (t : F)
    (h00 : t • a + (t • a + b) = 0)
    (h10 : a + d = 0)
    (k00 : t • a + (t • a + b) + a = 0) :
    a = 0 ∧ b = 0 ∧ d = 0 := by
  rw [h00, zero_add] at k00
  exact ⟨k00, by simpa only [k00, smul_zero, zero_add] using h00,
    (equal h10).symm.trans k00⟩

variable (P X : V →ₗ[F] V)

lemma off (t : F) (x : V) (hx : P x = 0) (sq : ∀ y, X (X y) = t • y)
    (poly : ∀ y, (P+X) ((P+X) y) + (P+X) y + y = 0) :
    P (X x) = X x + (t+1) • x := by
  have h := poly x
  simp only [LinearMap.add_apply, hx, zero_add, sq] at h
  apply equal
  simpa only [add_smul, one_smul, add_assoc, add_comm, add_left_comm] using h

/-- On the zero eigenspace, the composite of the two off-diagonal
blocks is the identity. -/
lemma composite (t : F) (x : V) (hx : P x = 0) (sq : ∀ y, X (X y) = t • y)
    (poly : ∀ y, (P+X) ((P+X) y) + (P+X) y + y = 0) :
    X (P (X x)) + P (X (P (X x))) = x := by
  have p := off P X t x hx sq poly
  have h : t = 0 ∨ t = 1 := (by decide : ∀ u : F, u = 0 ∨ u = 1) t
  rw [p, map_add, sq, map_smul, map_add P, map_smul P, hx, map_smul P, p]
  rcases h with rfl|rfl
  · rw [zero_add, one_smul, one_smul, zero_smul, smul_zero, zero_add,
        zero_add, ← add_assoc, cancel, zero_add, one_smul]
  · simp only [one_smul, CharTwo.add_self_eq_zero, zero_smul, add_zero]

end SelmerDescent.BlockError
