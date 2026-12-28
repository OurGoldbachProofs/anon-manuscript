import NoetherCalogeroMoserAndBrauerObstructions.NcmBTriangle
import NoetherCalogeroMoserAndBrauerObstructions.NcmBRestriction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

open MulAction

variable {G X : Type} [Group G] [MulAction G X]

/-- The adjusted one-cochain no longer depends on the point. -/
theorem phase_constant_gauge {D : G → X → BrauerPhase} {U : X → X → BrauerPhase}
    (hu : ∀ g x y, U (g • x) (g • y) - U x y = D g x - D g y)
    (t : BrauerPhase) (V : X → BrauerPhase)
    (hv : ∀ x y, x ≠ y → U x y = t + V x - V y) (g : G) (x y : X) :
    D g x - V (g • x) + V x = D g y - V (g • y) + V y := by
  by_cases e : x = y
  · rw [e]
  have h := (hu g x y).symm
  rw [hv _ _ e,hv _ _ ((MulAction.injective g).ne e)] at h
  rw [sub_eq_iff_eq_add.mp h]
  abel

/-- Descent from the stabilizer under a three-transitive action. -/
theorem phase_descend [IsMultiplyPretransitive G X 2] [IsMultiplyPretransitive G X 3]
    {c : G → G → BrauerPhase} {D : G → X → BrauerPhase} (hd : HasPhaseDefect c D)
    (he : ∀ (g : G) (x y : X), g • x = x → g • y = y → D g x = D g y)
    (a b d : X) (ha : a ≠ b ∧ b ≠ d ∧ a ≠ d) :
    ∃ f : G → BrauerPhase, ∀ g k, c g k = f g + f k - f (g*k) := by
  obtain ⟨U,hu⟩ := phase_pair_potential hd he a b ha.1
  obtain ⟨t,ht⟩ := phase_triangle_const hu a b d ha
  obtain ⟨V,hv⟩ := phase_triangle_exact a b d ha t ht
  refine ⟨fun g => D g a - V (g • a) + V a, fun g k => ?_⟩
  simp only
  rw [phase_constant_gauge hu t V hv g a (k • a), mul_smul, ← hd g k a]
  abel

theorem phase_fixed_exchange {c : unramifiedCocycles G} {D : G → X → BrauerPhase}
    (hd : HasPhaseDefect c.val D) (g h : G) (e : g*h = h*g) (x : X) (hx : g • x = x) :
    D g (h • x) = D g x := by
  have he := (hd g h x).trans ((brauer_cocycle_symmetric c g h e).trans (hd h g x).symm)
  rw [e,hx,add_comm (D h x) (D g x)] at he
  rw [sub_eq_sub_iff_add_eq_add, add_left_inj, add_left_inj] at he
  exact he

end NoetherCalogeroMoserAndBrauerObstructions
