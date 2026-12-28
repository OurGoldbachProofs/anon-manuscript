import NoetherCalogeroMoserAndBrauerObstructions.NcmBInduction
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

open MulAction

variable {G X : Type} [Group G] [MulAction G X]
variable {c : G → G → BrauerPhase} {D : G → X → BrauerPhase}

theorem phase_diff_mul (hd : HasPhaseDefect c D) (g h : G) (x y : X) :
    D (g*h) x - D (g*h) y =
      D g (h • x) - D g (h • y) + (D h x - D h y) := by
  have hx := eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (sub_eq_iff_eq_add.mp (hd g h x)).symm)
  have hy := eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (sub_eq_iff_eq_add.mp (hd g h y)).symm)
  rw [hx,hy]
  abel

theorem phase_pair_potential [IsMultiplyPretransitive G X 2] (hd : HasPhaseDefect c D)
    (he : ∀ (g : G) (x y : X), g • x = x → g • y = y → D g x = D g y)
    (a b : X) (hab : a ≠ b) :
    ∃ U : X → X → BrauerPhase, ∀ g x y,
      U (g • x) (g • y) - U x y = D g x - D g y := by
  classical
  have hr (x y : X) : ∃ r : G, x ≠ y → r • a = x ∧ r • b = y := by
    by_cases h : x = y
    · exact ⟨1, fun h' => (h' h).elim⟩
    obtain ⟨g,hg⟩ := is_two_pretransitive_iff.mp (inferInstance : IsMultiplyPretransitive G X 2) hab h
    exact ⟨g, fun _ => hg⟩
  choose r hr using hr
  refine ⟨fun x y => if x = y then 0 else D (r x y) a - D (r x y) b, fun g x y => ?_⟩
  by_cases e : x = y
  · subst y
    simp
  let s := r (g • x) (g • y)
  let u := g * r x y
  have hu := hr x y e
  have hs := hr _ _ (show g • x ≠ g • y from (MulAction.injective g).ne e)
  have ea : (s⁻¹ * u) • a = a := by
    rw [mul_smul, inv_smul_eq_iff]
    exact (show u • a = g • x by rw [show u = g * r x y from rfl, mul_smul, hu.1]).trans hs.1.symm
  have eb : (s⁻¹ * u) • b = b := by
    rw [mul_smul, inv_smul_eq_iff]
    exact (show u • b = g • y by rw [show u = g * r x y from rfl, mul_smul, hu.2]).trans hs.2.symm
  have h := phase_diff_mul hd s (s⁻¹ * u) a b
  rw [mul_inv_cancel_left, ea, eb, he _ _ _ ea eb, sub_self, add_zero] at h
  simp only [ite_eq_right e, ite_eq_right ((MulAction.injective g).ne e)]
  change D s a - D s b - (D (r x y) a - D (r x y) b) = _
  rw [← h, show u = g * r x y from rfl, phase_diff_mul hd, hu.1, hu.2, add_sub_cancel_right]

end NoetherCalogeroMoserAndBrauerObstructions
