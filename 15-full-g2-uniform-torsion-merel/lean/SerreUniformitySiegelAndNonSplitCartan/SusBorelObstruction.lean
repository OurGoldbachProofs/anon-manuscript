import SerreUniformitySiegelAndNonSplitCartan.SusSPlane

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan

open Symplectic
variable {K : Type} [Field K]

/-- Two elements suffice for the centralizer calculation, even for nonunits. -/
theorem flagCentralizer {a b c d t : K} (ht : t ≠ 1)
    (hd : ∀ x, actPlane a b c d (actPlane t 0 0 1 x) =
      actPlane t 0 0 1 (actPlane a b c d x))
    (hu : ∀ x, actPlane a b c d (actPlane 1 1 0 1 x) =
      actPlane 1 1 0 1 (actPlane a b c d x)) :
    b = 0 ∧ c = 0 ∧ a = d := by
  have hb := congrArg Prod.fst (hd (0,1))
  have hc := congrArg Prod.snd (hd (1,0))
  have ha := congrArg Prod.fst (hu (0,1))
  simp [actPlane] at hb hc ha
  refine ⟨?_, ?_, by linear_combination ha⟩
  · apply (mul_eq_zero.mp (show (t-1) * b = 0 by linear_combination -hb)).resolve_left
    exact sub_ne_zero.mpr ht
  · apply (mul_eq_zero.mp (show (t-1) * c = 0 by linear_combination hc)).resolve_left
    exact sub_ne_zero.mpr ht

theorem flagAntiRoot {a b c d t : K} (ht : t ≠ 1)
    (hd : ∀ x, actPlane a b c d (actPlane t 0 0 1 x) =
      actPlane t 0 0 1 (actPlane a b c d x))
    (hu : ∀ x, actPlane a b c d (actPlane 1 1 0 1 x) =
      actPlane 1 1 0 1 (actPlane a b c d x))
    (hf : ∀ x y, plane (actPlane a b c d x) (actPlane a b c d y) = -plane x y) :
    b = 0 ∧ c = 0 ∧ a = d ∧ a ^ 2 = -1 := by
  obtain ⟨rfl,rfl,rfl⟩ := flagCentralizer ht hd hu
  simpa [sq] using (planeAntiIff _ _ _ _).mp hf

end SerreUniformitySiegelAndNonSplitCartan
