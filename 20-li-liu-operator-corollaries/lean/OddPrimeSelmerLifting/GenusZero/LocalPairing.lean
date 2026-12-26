import OddPrimeSelmerLifting.GenusZero.Kodaira
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddPrimeSelmerLifting.GenusZero

section
variable {F : Type} [Field F]

/-- Mixed valuation-unit coordinates in dual bases. -/
def symbol (x y : F × F) := x.1*y.2+x.2*y.1

theorem perp (s : F) (y : F × F) :
    (∀ x : F × F, x.2 = s*x.1 → symbol x y = 0) ↔ y.2 = -s*y.1 := by
  constructor
  · intro h
    have a := h (1,s) (by simp)
    simp only [symbol,one_mul] at a
    rw [neg_mul]
    exact eq_neg_of_add_eq_zero_left a
  · intro h x e
    rw [symbol, e, h]
    ring

theorem units_perp (y : F × F) :
    (∀ x : F × F, x.1 = 0 → symbol x y = 0) ↔ y.1 = 0 := by
  constructor
  · intro h
    simpa [symbol] using h (0,1) rfl
  · intro h x e
    simp [symbol,h,e]

/-- An equivariant valuation at a fixed prime must vanish in a
nontrivial character component. -/
theorem no_valuation {V : Type} (act : V → V) (v : V → F) (x : V)
    {a : F} (nontriv : a ≠ 1) (fixed : v (act x) = v x)
    (eigen : v (act x) = a*v x) : v x = 0 := by
  have z : (a-1)*v x = 0 := by rw [sub_mul, one_mul, ← eigen, fixed, sub_self]
  exact (mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr nontriv)

theorem odd_unit {x : F} (conj : x = -x) (odd : (2:F) ≠ 0) : x = 0 := by
  have h : (2:F)*x = 0 := by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp conj
  exact (mul_eq_zero.mp h).resolve_left odd

end

end OddPrimeSelmerLifting.GenusZero
