import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

-- Arithmetic statements. The type of the group and its tuple precede each evaluation.
abbrev Index (d : ℕ) := Option (Option (Fin d))

def GoodSupport {d : ℕ} (s : Index d → ℕ) : Prop :=
  Function.Injective s ∧ s none = 113 ∧ s (some none) = 2 ∧
    ∀ i, Nat.Prime (s (some (some i))) ∧ s (some (some i)) % 8 = 1

abbrev FrobeniusSystem (d : ℕ) :=
  ∀ (G : Type) [Group G] [Finite G], (Index d → G) → Index d → G

def Realizes (G : Type) [Group G] (S : Finset ℕ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E),
    IsGalois ℚ E ∧ NumberField.IsTotallyReal E ∧
    Nonempty ((E ≃ₐ[ℚ] E) ≃* G) ∧ (NumberField.discr E).natAbs.primeFactors = S

def KochShafarevichPresentation {d : ℕ} (s : Index d → ℕ) (F : FrobeniusSystem d) : Prop :=
  ∀ (G : Type) [Group G] [Finite G], IsPGroup 2 G →
    ∀ x : Index d → G, Subgroup.closure (Set.range x) = ⊤ →
      (∀ i, i ≠ some none → F G x i * x i * (F G x i)⁻¹ = x i ^ s i) →
        ∃ S : Finset ℕ, S ⊆ Finset.univ.image s ∧ Realizes G S

-- Only the coefficients Y, XY and YY of the normalized lift at 113 are used.
def HigherMasseyRealization {d : ℕ} (F : FrobeniusSystem d) : Prop :=
  ∀ (G : Type) [Group G] [Finite G], IsPGroup 2 G →
    ∀ (x : Index d → G) (u v w z : G → ZMod 2),
    (∀ a b, u (a*b) = u a + u b) →
    (∀ a b, v (a*b) = v a + v b) →
    (∀ a b, w (a*b) = w a + w b + u a * v b) →
    (∀ a b, z (a*b) = z a + z b + v a * v b) →
    (∀ i, u (x i) = (if i = none then 1 else 0) ∧
      v (x i) = (if i = some none then 1 else 0) ∧ w (x i) = 0 ∧ z (x i) = 0) →
      v (F G x none) = 0 ∧ w (F G x none) = 0 ∧ z (F G x none) = 0

def CyclotomicFrobenius {d : ℕ} (F : FrobeniusSystem d) : Prop :=
  ∀ (G : Type) [Group G] [Finite G], IsPGroup 2 G →
    ∀ (x : Index d → G) (c : ℕ) (χ : G → ZMod (4^c)),
    χ 1 = 1 → (∀ a b, χ (a*b) = χ a * χ b) →
    (∀ i, χ (x i) = if i = some none then 5 else 1) → χ (F G x none) = 113

def KroneckerWeberAbelianization : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (S : Finset ℕ), Realizes G S →
    Group.rank (Group.Abelianization G) ≤ S.card

-- The degree-four cyclotomic splitting case of the conditional prime estimate.
def EffectiveERHChebotarev : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ q : ℕ, Nat.Prime q ∧ q % 8 = 1 ∧ n^3 < q ∧ q < (n+1)^3

def DirichletGRH : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2

def GRHChebotarev : Prop := DirichletGRH → EffectiveERHChebotarev

end BostonMarkinMinimalRamificationLifting

end
