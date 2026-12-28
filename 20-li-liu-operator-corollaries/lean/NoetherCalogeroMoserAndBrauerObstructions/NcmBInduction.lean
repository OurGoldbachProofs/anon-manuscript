import NoetherCalogeroMoserAndBrauerObstructions.NcmBCohomology
import Mathlib.GroupTheory.GroupAction.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

variable {G X : Type} [Group G] [MulAction G X]

/-- A potential with prescribed two-cocycle defect on an action. -/
def HasPhaseDefect (c : G → G → BrauerPhase) (D : G → X → BrauerPhase) : Prop :=
  ∀ (g h : G) (x : X), D g (h • x) + D h x - D (g*h) x = c g h

/-- Induce a splitting on a point stabilizer by an arbitrary transversal. -/
theorem phase_induce {c : G → G → BrauerPhase} (hc : IsPhaseCocycle c)
    (H : Subgroup G) (hH : SplitsOnSubgroup c H) (r : X → G)
    (hr : ∀ (g : G) (x : X), (r (g • x))⁻¹ * (g * r x) ∈ H) :
    ∃ D : G → X → BrauerPhase, HasPhaseDefect c D := by
  obtain ⟨f,hf⟩ := hH
  let k (g : G) (x : X) := (r (g • x))⁻¹ * (g * r x)
  have he (g : G) (x : X) : r (g • x) * k g x = g * r x := mul_inv_cancel_left .. 
  have hm (g h : G) (x : X) : k g (h • x) * k h x = k (g*h) x := by
    apply mul_left_cancel (a := r ((g*h) • x))
    rw [he, mul_smul, ← mul_assoc, he, mul_assoc, he, mul_assoc]
  refine ⟨fun g x => c g (r x) - c (r (g • x)) (k g x) + f (k g x), ?_⟩
  intro g h x
  have h₀ := hf _ (hr g (h • x)) _ (hr h x)
  change c (k g (h • x)) (k h x) = f (k g (h • x)) + f (k h x) - f (k g (h • x) * k h x) at h₀
  rw [hm] at h₀
  have h₁ := hc g h (r x)
  have h₂ := hc g (r (h • x)) (k h x)
  have h₃ := hc (r (g • h • x)) (k g (h • x)) (k h x)
  rw [he] at h₂
  rw [he, hm, h₀] at h₃
  simp only [mul_smul]
  have h₄ := congrArg (fun z => z - c (g*h) (r x)) h₁
  rw [add_sub_cancel_right] at h₄
  rw [h₄, (eq_sub_iff_add_eq.mpr (add_comm _ _ |>.trans h₂.symm)),
    (eq_sub_iff_add_eq.mpr (add_comm _ _ |>.trans h₃.symm))]
  abel

end NoetherCalogeroMoserAndBrauerObstructions
