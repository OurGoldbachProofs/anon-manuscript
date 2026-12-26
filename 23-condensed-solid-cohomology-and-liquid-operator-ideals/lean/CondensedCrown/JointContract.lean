import CondensedApex.ProjectionCost

/-! A common table for all linear maps of bounded source dimension. -/

noncomputable section
namespace CondensedCrown.Joint
open CondensedApex.Projection Finset Module

def Contract (q : ℕ) [Fact q.Prime] (Y : Type) [AddCommGroup Y] [Fintype Y]
    [Module (ZMod q) Y] (a c l b K : ℕ) : Prop :=
  ∃ (P : (u : ℕ) → Fin (K^2) → Y →ₗ[ZMod q] (Fin u → ZMod q)) (w C : ℕ → ℝ),
    (∀ u, |w u| ≤ 3^(l+1)) ∧ (∀ k, |C k| ≤ 3^(l+1)) ∧
    (∀ k, a ≤ k → k ≤ c → C k = 1) ∧ (∀ k, c < k → C k = 0) ∧
    ∀ {V : Type} [AddCommGroup V] [Fintype V] [Module (ZMod q) V]
      (A : V →ₗ[ZMod q] Y), finrank (ZMod q) V ≤ l →
      |C (finrank (ZMod q) V) * full A -
        ∑ u ∈ Icc a c, w u * (((K:ℝ)^2)⁻¹ * ∑ j, full ((P u j).comp A))| ≤
        3^(l+1)*(((↑(l*b+l+1:ℕ):ℝ)*q+2)/K)

end CondensedCrown.Joint
