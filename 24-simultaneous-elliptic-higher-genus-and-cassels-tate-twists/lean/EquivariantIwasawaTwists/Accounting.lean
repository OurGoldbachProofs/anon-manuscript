import EquivariantIwasawaTwists.Interfaces
import EquivariantIwasawaTwists.Series

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EquivariantIwasawaTwists
open Finset Module

theorem weighted_order {G V ι : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [Fintype ι] {ρ : Representation ℂ G V} {d : ι → ℕ}
    {τ : (i : ι) → Representation ℂ G (Fin (d i) → ℂ)}
    [∀ i, FiniteDimensional ℂ ((τ i).IntertwiningMap ρ)]
    (law : ArtinOrders G V ι ρ d τ)
    (decomp : V ≃ₗ[ℂ] ((i : ι) → Fin (d i) → (τ i).IntertwiningMap ρ)) :
    finrank ℂ V = ∑ i, d i * law.order i := by
  classical
  rw [decomp.finrank_eq,finrank_pi_fintype]
  apply sum_congr rfl
  intro i _
  rw [finrank_pi_fintype,law.formula,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

theorem kato_boundary {p : ℕ} {R : Type} [CommRing R] {P : Ideal R} [P.IsPrime]
    {V M : Type} [AddCommGroup V] [Module (Localization.AtPrime P) V]
    [AddCommGroup M] [Module (Localization.AtPrime P) M]
    (x : KatoAt p P V M) : p ≠ 2 ∧ ¬ (2 : R) ∈ P := by
  have := x.odd
  exact ⟨by omega, x.away⟩

namespace EulerData

theorem no_leak (x : EulerData) (s : x.sha = 0) (c : x.components = 0)
    (r : x.reduction = 0) : x.constantTerm = 0 ∧ x.torsion = 0 := by
  have := x.relation
  omega

theorem jump (a b c : EulerData)
    (facts : a.sha = 0 ∧ b.sha = 0 ∧ c.sha = 0 ∧
      a.components = 1 ∧ b.components = 0 ∧ c.components = 0 ∧
      a.torsion = 1 ∧ b.torsion = 0 ∧ c.torsion = 1 ∧
      a.reduction = 1 ∧ b.reduction = 1 ∧ c.reduction = 1)
    (ma mb mc : ℕ) (la lb lc : ℕ)
    (weierstrass : (la = 0 → a.constantTerm = ma) ∧ (lb = 0 → b.constantTerm = mb) ∧
      (lc = 0 → c.constantTerm = mc))
    (isogeny : la = lc ∧ lb = lc) (bound : lc ≤ c.constantTerm) :
    (ma,mb,mc) = (1,2,0) ∧ la = 0 ∧ lb = 0 ∧ lc = 0 := by
  have := a.relation
  have := b.relation
  have := c.relation
  simp only [Prod.mk.injEq]
  omega

end EulerData

namespace KidaData
variable {p : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem cyclic (x : KidaData p ι κ) (h : x.layers = 1)
    (a : ∀ i, x.splitIndex i = p) (b : ∀ i, x.goodIndex i = p) :
    x.topLambda = x.baseLambda + (p-1) *
      (x.baseLambda + Fintype.card ι + 2*Fintype.card κ) := by
  rw [x.equality,x.power,h,pow_one]
  simp only [a,b,sum_const,card_univ,smul_eq_mul]
  have hp : p = p-1+1 := by have := x.odd; omega
  conv_lhs => lhs; lhs; lhs; rw [hp]
  ring

theorem primitive (x : KidaData p ι κ) (h : x.layers = 1)
    (a : ∀ i, x.splitIndex i = p) (b : ∀ i, x.goodIndex i = p)
    (t : ℕ) (d : x.topLambda = x.baseLambda + (p-1)*t) :
    t = x.baseLambda + Fintype.card ι + 2*Fintype.card κ := by
  have pos : 0 < p-1 := by have := x.odd; omega
  exact Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel (d.symm.trans (x.cyclic h a b)))

theorem two_layers (a b c u v w : ℕ) (x : b = u*a+v) (y : c = p*b+w) :
    c = p*u*a+p*v+w := by rw [x] at y; rw [y]; ring

end KidaData

/-- Comparison with the same imprimitive series, including subtraction
of the new local terms. -/
theorem transfer {ι : Type} [Fintype ι] (a b : ℕ) (old new extra : ι → ℕ)
    (congr : a + ∑ i, old i = b + ∑ i, new i)
    (localEq : ∀ i, old i = new i + extra i) :
    b = a + ∑ i, extra i := by
  simp_rw [localEq] at congr
  rw [sum_add_distrib] at congr
  omega

theorem weight_one {p q a : ℕ} [Fact p.Prime] :
    (1 - (a : ZMod p) * (q : ZMod p)⁻¹ = 0) ↔
      (a : ZMod p) = q ∧ (q : ZMod p) ≠ 0 := by
  by_cases h : (q : ZMod p) = 0
  · simp [h]
  rw [sub_eq_zero,eq_comm,← div_eq_mul_inv,div_eq_one_iff_eq h]
  simp [h]
end EquivariantIwasawaTwists
