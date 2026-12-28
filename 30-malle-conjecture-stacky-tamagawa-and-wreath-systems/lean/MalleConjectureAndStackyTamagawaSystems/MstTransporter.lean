import MalleConjectureAndStackyTamagawaSystems.MstFrobeniusClass

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {G : Type*} [Group G]

/-- All target fibers of the orbit map have the same size. -/
def shiftTransport (x y z t : G) (h : t * y * t⁻¹ = z) :
    transport x y ≃ transport x z where
  toFun f := ⟨t * f.val, by
    calc
      _ = t * (f.val * x * f.val⁻¹) * t⁻¹ := by group
      _ = z := by rw [f.property,h]⟩
  invFun f := ⟨t⁻¹ * f.val, by
    calc
      _ = t⁻¹ * (f.val * x * f.val⁻¹) * t := by group
      _ = y := by rw [f.property, ← h]; group⟩
  left_inv f := Subtype.ext (inv_mul_cancel_left _ _)
  right_inv f := Subtype.ext (mul_inv_cancel_left _ _)

theorem transportConstant {x y z : G} (h : IsConj y z) :
    Nat.card (transport x y) = Nat.card (transport x z) := by
  obtain ⟨t,ht⟩ := isConj_iff.mp h
  exact Nat.card_congr (shiftTransport x y z t ht)

def conjugateLabel (x f : G) : (ConjClasses.mk x).carrier :=
  ⟨f * x * f⁻¹, ConjClasses.mem_carrier_iff_mk_eq.2
    (ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨f,rfl⟩ : IsConj x _).symm)⟩

end MalleConjectureAndStackyTamagawaSystems
