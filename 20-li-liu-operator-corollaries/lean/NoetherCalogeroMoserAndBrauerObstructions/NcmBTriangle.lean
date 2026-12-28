import NoetherCalogeroMoserAndBrauerObstructions.NcmBPairPotential
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

open MulAction

variable {G X : Type} [Group G] [MulAction G X]

def brauerTriple (x y z : X) (h : x ≠ y ∧ y ≠ z ∧ x ≠ z) : Fin 3 ↪ X where
  toFun := ![x,y,z]
  inj' := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h.1,h.2.1,h.2.2,Ne.symm h.1,Ne.symm h.2.1,Ne.symm h.2.2]

theorem phase_triangle_const [IsMultiplyPretransitive G X 3]
    {D : G → X → BrauerPhase} {U : X → X → BrauerPhase}
    (hu : ∀ g x y, U (g • x) (g • y) - U x y = D g x - D g y)
    (a b d : X) (ha : a ≠ b ∧ b ≠ d ∧ a ≠ d) :
    ∃ t, ∀ x y z, x ≠ y → y ≠ z → x ≠ z → U x y + U y z - U x z = t := by
  refine ⟨U a b + U b d - U a d, fun x y z hxy hyz hxz => ?_⟩
  obtain ⟨g,hg⟩ := exists_smul_eq G (brauerTriple a b d ha) (brauerTriple x y z ⟨hxy,hyz,hxz⟩)
  have ea : g • a = x := Function.Embedding.ext_iff.mp hg 0
  have eb : g • b = y := Function.Embedding.ext_iff.mp hg 1
  have ed : g • d = z := Function.Embedding.ext_iff.mp hg 2
  rw [← ea, ← eb, ← ed, sub_eq_iff_eq_add.mp (hu g a b),
    sub_eq_iff_eq_add.mp (hu g b d), sub_eq_iff_eq_add.mp (hu g a d)]
  abel

theorem phase_triangle_exact {U : X → X → BrauerPhase} (a b d : X)
    (ha : a ≠ b ∧ b ≠ d ∧ a ≠ d) (t : BrauerPhase)
    (ht : ∀ x y z, x ≠ y → y ≠ z → x ≠ z → U x y + U y z - U x z = t) :
    ∃ V : X → BrauerPhase, ∀ x y, x ≠ y → U x y = t + V x - V y := by
  classical
  refine ⟨fun x => if x = a then t else U x a, fun x y h => ?_⟩
  by_cases e : y = a
  · subst y
    simp [h]
  by_cases f : x = a
  · subst x
    obtain ⟨z,hz,hz'⟩ : ∃ z, a ≠ z ∧ y ≠ z := by
      by_cases g : y = b
      · exact ⟨d,ha.2.2,g.symm ▸ ha.2.1⟩
      exact ⟨b,ha.1,g⟩
    have q := eq_sub_iff_add_eq.mpr (sub_eq_iff_eq_add.mp (ht a y z h hz' hz))
    have r := eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (sub_eq_iff_eq_add.mp
      (ht y a z e hz hz')))
    simp only [ite_eq_right e, ite_true]
    rw [q,r]
    abel
  simp only [ite_eq_right e, ite_eq_right f]
  exact eq_sub_iff_add_eq.mpr (sub_eq_iff_eq_add.mp (ht x y a h e f))

end NoetherCalogeroMoserAndBrauerObstructions
