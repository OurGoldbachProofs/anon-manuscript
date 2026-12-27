import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace KugaSatakeCliffordLifting

/-- Parameter spaces for integral presentations of rational cycles.
The index d measures complexity including both signs and clearing denominators. -/
structure CycleAtlas (B : Type*) [TopologicalSpace B] (C : ℕ → Type*)
    [∀ d, TopologicalSpace (C d)] (Z : B → Type*) (H : B → Type*)
    (cl : ∀ b, Z b → H b) (target : ∀ b, H b) where
  base : ∀ d, C d → B
  cycle : ∀ d, (t : C d) → Z (base d t)
  properImage : ∀ d, IsClosedMap (base d)
  specialize : ∀ d, IsClosed {t : C d | cl _ (cycle d t) = target _}

/-- Good reductions with cycle witnesses. No boundedness or density is built in. -/
structure Reductions (P B : Type*) (C : ℕ → Type*) [TopologicalSpace B]
    [∀ d, TopologicalSpace (C d)] (Z H : B → Type*) (cl : ∀ b, Z b → H b)
    (target : ∀ b, H b) (A : CycleAtlas B C Z H cl target) where
  point : P → B
  cost : P → ℕ
  parameter : ∀ p, C (cost p)
  liesOver : ∀ p, A.base _ (parameter p) = point p
  classEq : ∀ p, cl _ (A.cycle _ (parameter p)) = target _

/-- Atomic closure laws for cycle-induced linear maps. The first two maps
are the embeddings, the third is a cycle-induced retraction on the target.
Algebraicity of the two embeddings and of the middle map are separate hypotheses. -/
structure CycleMaps (V W X Y : Type*) [AddCommGroup V] [Module ℚ V] [AddCommGroup W]
    [Module ℚ W] [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y] where
  left : Submodule ℚ (V →ₗ[ℚ] X)
  middle : Submodule ℚ (X →ₗ[ℚ] Y)
  right : Submodule ℚ (W →ₗ[ℚ] Y)
  backward : Submodule ℚ (Y →ₗ[ℚ] W)
  composite : Submodule ℚ (V →ₗ[ℚ] W)
  transpose : (W →ₗ[ℚ] Y) → (Y →ₗ[ℚ] W)
  duality : ∀ g ∈ right, transpose g ∈ backward
  compose : ∀ a ∈ left, ∀ m ∈ middle, ∀ b ∈ backward, b.comp (m.comp a) ∈ composite

/-- Pull and transfer on a quotient outside its exceptional locus. -/
structure DoubleCover (V W : Type*) [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] where
  pull : V →ₗ[ℚ] W
  push : W →ₗ[ℚ] V
  deck : W →ₗ[ℚ] W
  degree : ∀ x, push (pull x) = (2 : ℚ) • x
  orbit : ∀ y, pull (push y) = y + deck y
  invariant : ∀ x, deck (pull x) = pull x

end KugaSatakeCliffordLifting
