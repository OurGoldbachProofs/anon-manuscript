import Mathlib

noncomputable section
namespace CondensedAnalytic.OperatorIdeals.Geometry
open Module
variable {p : ℕ} [Fact p.Prime] {E : Type} [AddCommGroup E] [Module (ZMod p) E]

def Skew (B : LinearMap.BilinForm (ZMod p) E) (A : E →ₗ[ZMod p] E) : Prop :=
  ∀ u v, B (A u) v = -B (A v) u

def Totally (B : LinearMap.BilinForm (ZMod p) E) (W : Submodule (ZMod p) E) : Prop :=
  ∀ x ∈ W, ∀ y ∈ W, B x y = 0

def Bad (B : LinearMap.BilinForm (ZMod p) E) (j : ℕ) (A : E →ₗ[ZMod p] E) : Prop :=
  (∃ W : Submodule (ZMod p) E, finrank (ZMod p) W = j+3 ∧ ∀ x ∈ W, A x = 0) ∨
  (∃ (W : Submodule (ZMod p) E) (c : ZMod p), finrank (ZMod p) W = j+2 ∧
    Totally B W ∧ ∀ x ∈ W, A x = c • x)

variable [Fintype E] [DecidableEq E]
def SpectrumBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : Type) [AddCommGroup E] [Module (ZMod p) E] [Fintype E] [DecidableEq E],
  3 ≤ p → ∀ B : LinearMap.BilinForm (ZMod p) E, B.IsSymm → B.Nondegenerate →
  finrank (ZMod p) E = 7 → ∀ R : Finset E, (∀ x ∈ R, x ≠ 0 ∧ B x x = 0) →
  (∀ x ∈ R, ∀ y ∈ R, ∀ c : ZMod p, y = c • x → y = x) →
  ∀ (A : E →ₗ[ZMod p] E), Skew B A → ∀ j : ℕ, j ≤ 3 → ¬ Bad B j A →
    (R.filter (fun x => ∃ c : ZMod p, A x = c • x)).card ≤ 21*p^j
end CondensedAnalytic.OperatorIdeals.Geometry
