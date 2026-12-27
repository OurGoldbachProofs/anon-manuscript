import Mathlib
import UniformLangHeight.FiberInequality

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace UniformLangHeight.EquationSpace

variable {G K V : Type*} [AddCommGroup G] [Field K] [AddCommGroup V] [Module K V]

/-- Evaluation uses a choice of a representative at each projective point.
Only the vanishing of a homogeneous equation matters. -/
def vanish (ev : G → V →ₗ[K] K) (W : Set G) : Submodule K V where
  carrier := {f | ∀ x ∈ W, ev x f = 0}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg x hx
    rw [map_add,hf x hx,hg x hx,add_zero]
  smul_mem' := by
    intro c f hf x hx
    rw [map_smul,hf x hx,smul_zero]

def TranslateEquations (ev : G → V →ₗ[K] K) (Z : Set G) : Prop :=
  ∀ a x, x+a ∉ Z → ∃ f, ev x f ≠ 0 ∧ ∀ y, y+a ∈ Z → ev y f = 0

theorem coreEquations {ev : G → V →ₗ[K] K} {Z : Set G}
    (h : TranslateEquations ev Z) (S : Set G) (n : ℕ) :
    TranslateEquations ev (TranslateIntersection.core S Z n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro a x hx
    by_cases he : x+a ∈ TranslateIntersection.core S Z n
    · have hn : ¬ ∀ s ∈ S, x+a+s ∈ TranslateIntersection.core S Z n :=
        fun hall => hx ⟨he,hall⟩
      push Not at hn
      obtain ⟨s,hs,hxs⟩ := hn
      rw [add_assoc] at hxs
      obtain ⟨f,hf,hv⟩ := ih (a+s) x hxs
      refine ⟨f,hf,fun y hy => hv y ?_⟩
      rw [← add_assoc]
      exact hy.2 s hs
    · obtain ⟨f,hf,hv⟩ := ih a x he
      exact ⟨f,hf,fun y hy => hv y hy.1⟩

theorem dimensionBound [FiniteDimensional K V] {ev : G → V →ₗ[K] K} {Z : Set G}
    (h : TranslateEquations ev Z) :
    TranslateIntersection.BoundedCuts Z (Module.finrank K V) := by
  intro S
  let W := TranslateIntersection.core S Z
  refine ⟨fun n => Module.finrank K (vanish ev (W n)),fun _ => Submodule.finrank_le _,?_⟩
  intro n hn
  have sub : W (n+1) ⊆ W n := fun _ hx => hx.1
  have diff : ¬ W n ⊆ W (n+1) := fun he => hn (Set.Subset.antisymm he sub)
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp diff
  obtain ⟨f,hf,hv⟩ := coreEquations h S (n+1) 0 x (by simpa using hx')
  have good : f ∈ vanish ev (W (n+1)) :=
    fun y hy => hv y (by simpa using hy)
  apply Submodule.finrank_lt_finrank_of_lt
  exact ⟨fun _ he y hy => he y (sub hy),fun he => hf (he good x hx)⟩

theorem gridCuts [FiniteDimensional K V] {ev : G → V →ₗ[K] K}
    {m : ℕ} {bad : Set (Fin m → G)} (hp : bad ≠ Set.univ)
    (eq : ∀ y i, TranslateEquations ev (FiberInequality.line y i ⁻¹' bad)) :
    FiberInequality.ProperCuts bad (Module.finrank K V) :=
  ⟨hp,fun y i => dimensionBound (eq y i)⟩

end UniformLangHeight.EquationSpace

#print axioms UniformLangHeight.EquationSpace.coreEquations
#print axioms UniformLangHeight.EquationSpace.dimensionBound
#print axioms UniformLangHeight.EquationSpace.gridCuts
