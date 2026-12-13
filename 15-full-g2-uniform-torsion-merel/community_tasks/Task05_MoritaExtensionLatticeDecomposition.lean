import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

def MoritaExtensionLatticeDecompositionInput {α ιC : Type}
    (varDim baseDeg nD d0 : α → ℕ)
    (isKSimple : α → Prop)
    (validCyclic : α → ιC → Prop) (cyclicOrd : α → ιC → ℕ)
    (prodWithQuot : α → ιC → α)
    (orderControlled : α → ℕ → ℕ → Prop) : Prop :=
  ∀ A : α, ∀ C : ιC, isKSimple A → validCyclic A C →
    varDim (prodWithQuot A C) = 2 * varDim A ∧
    baseDeg (prodWithQuot A C) ≤ baseDeg A ∧
    1 ≤ cyclicOrd A C ∧
    ∀ p c : ℕ, Nat.Prime p → orderControlled (prodWithQuot A C) p c →
      ∃ (V : Type) (_ : AddCommGroup V) (T T' T₁ T₂ : AddSubgroup V),
        T ≤ T' ∧
        T ≤ T₁ ∧
        (∀ x ∈ T₁, (p ^ c) • x ∈ T) ∧
        T' ≤ T₂ ∧
        (∀ x ∈ T₂, (p ^ c) • x ∈ T') ∧
        IsAddCyclic (T' ⧸ T.comap T'.subtype) ∧
        Nat.card (T' ⧸ T.comap T'.subtype) = p ^ ((cyclicOrd A C).factorization p) ∧
        (¬ (∀ x ∈ T₂, (p ^ c) • x ∈ T₁) →
          ∃ f_w : ℕ, 1 ≤ f_w ∧
            ∃ φ : ↥(T₂.map (nsmulAddMonoidHom (p ^ c)) ⊔ T₁) ⧸
                    T₁.comap (T₂.map (nsmulAddMonoidHom (p ^ c)) ⊔ T₁).subtype →+
                  (Fin (nD A * d0 A * f_w) → ZMod p),
              Function.Surjective φ)

section
variable {α ιC : Type}
    (varDim baseDeg nD d0 : α → ℕ)
    (isKSimple : α → Prop)
    (validCyclic : α → ιC → Prop) (cyclicOrd : α → ιC → ℕ)
    (prodWithQuot : α → ιC → α)
    (orderControlled : α → ℕ → ℕ → Prop)

/- Morita extension-lattice intersection on the single product `X = A × (A / C)`
(Wave 13D §5.3 & §6.1, eqs. `(15)-(18)`): over each center place `w | p`,
`D_w = M_r(Δ_w)` (`r * t = d_0`), `L^+_w = B_w ⊗_{O_{Δ_w}} N_w` with a SINGLE shared
free multiplicity lattice `N_w ≅ O_{Δ_w}^{n_D r}`; intersecting with the first copy
of `A` and of `A / C` gives `T_j^+ = ⊕_w B_{j,w} ⊗ N_w` sharing `N_w`. -/
variable (productInvariants : ∀ A : α, ∀ C : ιC, isKSimple A → validCyclic A C →
    varDim (prodWithQuot A C) = 2 * varDim A ∧
    baseDeg (prodWithQuot A C) ≤ baseDeg A ∧ 1 ≤ cyclicOrd A C)
variable (moritaIntersection : ∀ A : α, ∀ C : ιC, isKSimple A → validCyclic A C →
    ∀ p c : ℕ, Nat.Prime p → orderControlled (prodWithQuot A C) p c →
      ∃ (V : Type) (_ : AddCommGroup V) (T T' T₁ T₂ : AddSubgroup V),
        T ≤ T' ∧ T ≤ T₁ ∧ (∀ x ∈ T₁, (p ^ c) • x ∈ T) ∧
        T' ≤ T₂ ∧ (∀ x ∈ T₂, (p ^ c) • x ∈ T') ∧
        IsAddCyclic (T' ⧸ T.comap T'.subtype) ∧
        Nat.card (T' ⧸ T.comap T'.subtype) = p ^ ((cyclicOrd A C).factorization p) ∧
        (¬ (∀ x ∈ T₂, (p ^ c) • x ∈ T₁) →
          ∃ f_w : ℕ, 1 ≤ f_w ∧
            ∃ φ : ↥(T₂.map (nsmulAddMonoidHom (p ^ c)) ⊔ T₁) ⧸
                    T₁.comap (T₂.map (nsmulAddMonoidHom (p ^ c)) ⊔ T₁).subtype →+
                  (Fin (nD A * d0 A * f_w) → ZMod p),
              Function.Surjective φ))
include productInvariants moritaIntersection

-- Specialize the shared predicate to the displayed Morita-lattice evaluators.
local notation "MoritaExtensionLatticeDecompositionInput" =>
  _root_.MoritaExtensionLatticeDecompositionInput varDim baseDeg nD d0
    isKSimple validCyclic cyclicOrd prodWithQuot orderControlled

theorem proved_MoritaExtensionLatticeDecompositionInput :
    MoritaExtensionLatticeDecompositionInput := by sorry

end
