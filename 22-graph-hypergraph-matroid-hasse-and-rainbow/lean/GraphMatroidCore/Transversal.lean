import GraphMatroidCore.LatinSign
import Mathlib.SetTheory.Cardinal.Finite

namespace GraphMatroid
open Equiv
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Rows are indexed bases. A column is a permitted transversal. -/
def Table (P : (I → I) → Prop) := {a : I → Perm I // ∀ j, P (fun i => a i j)}

instance (P : (I → I) → Prop) : Finite (Table P) :=
  inferInstanceAs (Finite {a : I → Perm I // ∀ j, P (fun i => a i j)})

variable (P : (I → I) → Prop)

def shuffle (x : Table P) (a : Perm I) : Table P :=
  ⟨fun i => x.val i * a, fun j => x.property (a j)⟩

def normalizeTable (i : I) :
    Table P ≃ Perm I × {x : Table P // x.val i = 1} where
  toFun x := (x.val i, ⟨shuffle P x (x.val i)⁻¹, mul_inv_cancel _⟩)
  invFun t := shuffle P t.2.val t.1
  left_inv x := Subtype.ext (funext fun _ => inv_mul_cancel_right _ _)
  right_inv t := by
    apply Prod.ext
    · change t.2.val.val i * t.1 = _
      rw [t.2.property, one_mul]
    · apply Subtype.ext
      apply Subtype.ext
      funext j
      change t.2.val.val j * t.1 * (t.2.val.val i * t.1)⁻¹ = _
      rw [t.2.property, one_mul, mul_inv_cancel_right]

theorem rotaFactor (i : I) :
    (Fintype.card I).factorial ∣ Nat.card (Table P) := by
  rw [Nat.card_congr (normalizeTable P i), Nat.card_prod, Nat.card_eq_fintype_card
    (α := Perm I), Fintype.card_perm]
  exact dvd_mul_right _ _

theorem repeatedBases (G : Type*) [AddGroup G] :
    Nonempty (Table (fun a : G → G => Function.Bijective a)) :=
  ⟨⟨fun i => Equiv.addLeft i, fun j => (Equiv.addRight j).bijective⟩⟩

end GraphMatroid
