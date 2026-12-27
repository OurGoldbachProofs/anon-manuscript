import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GaloisEmbeddingAndMassey

/-- Ordinary unramified tower, all real places split. The last parameter
is the dimension of the roots of unity killed by the selected prime. -/
def RelationBound (d r r₁ r₂ δ : ℕ) : Prop := r + 1 ≤ d + r₁ + r₂ + δ

namespace Window
noncomputable section

def height (N X : ℕ) := Real.log (2 * (N : ℝ) * X)

def primes (N : ℕ) (C : ℕ → Prop) (x : ℕ) := by
  classical
  exact (Finset.range (x+1)).filter (fun q => q.Prime ∧ ¬ q ∣ N ∧ C q)

def interval (N : ℕ) (C : ℕ → Prop) (X H : ℕ) :=
  primes N C (X+H) \ primes N C X

def theta (N : ℕ) (C : ℕ → Prop) (x : ℕ) := ∑ q ∈ primes N C x, Real.log (q : ℝ)

/-- Two normalized Chebotarev estimates for a Frobenius condition of
density δ after removal of powers, ramified primes and primes dividing N. -/
def Endpoints (N n X H : ℕ) (δ : ℝ) (C : ℕ → Prop) : Prop :=
  ∀ t : ℕ, t = X ∨ t = X+H →
    |theta N C t / δ - (t : ℝ)| ≤ 100 * n * Real.sqrt X * height N X ^ 2

end
end Window

namespace LocalGlobal

/-- Exactness in degree one in chosen local coordinates. -/
def Duality {G I J : Type*} [Fintype I] (m : ℕ)
    (res : G → I → ZMod m) (dual : J → I → ZMod m) : Prop :=
  ∀ x : I → ZMod m, (∃ g, res g = x) ↔ ∀ j, ∑ i, x i * dual j i = 0

/-- Detection of a central embedding obstruction by local splitting. -/
def Detection {G I : Type*} [Group G] [TopologicalSpace G]
    (L : I → Type*) [∀ i, Group (L i)] [∀ i, TopologicalSpace (L i)]
    (p : ℕ) (loc : ∀ i, L i →* G) : Prop :=
  ∀ c : G → G → ZMod p, Continuous (Function.uncurry c) →
    (∀ g h k, c g h + c (g*h) k = c g (h*k) + c h k) →
    (∀ i, ∃ b : L i → ZMod p, Continuous b ∧ ∀ g h,
      b (g*h) - b g - b h = c (loc i g) (loc i h)) →
    ∃ b : G → ZMod p, Continuous b ∧ ∀ g h, b (g*h) - b g - b h = c g h

/-- Proper solution of a specified finite central embedding problem. -/
def ProperSolution {Γ E B : Type*} [Group Γ] [Group E] [Group B]
    [TopologicalSpace Γ] [TopologicalSpace E]
    (π : E →* B) (ρ : Γ →* B) (inertia : ℕ → Subgroup Γ)
    (S : Finset ℕ) : Prop :=
  ∃ f : Γ →* E, Continuous f ∧ Function.Surjective f ∧ π.comp f = ρ ∧
    ∀ q : ℕ, q.Prime → q ∉ S → inertia q ≤ f.ker

/-- Form of a one-prime Scholz lifting input. The allowed Frobenius
condition and all applicability hypotheses must be supplied separately. -/
def AuxiliaryLift {Γ E B : Type*} [Group Γ] [Group E] [Group B]
    [TopologicalSpace Γ] [TopologicalSpace E]
    (π : E →* B) (ρ : Γ →* B) (inertia : ℕ → Subgroup Γ)
    (S : Finset ℕ) (allowed : ℕ → Prop) : Prop :=
  ∀ q : ℕ, q.Prime → q ∉ S → allowed q → ProperSolution π ρ inertia (insert q S)

end LocalGlobal
end GaloisEmbeddingAndMassey
