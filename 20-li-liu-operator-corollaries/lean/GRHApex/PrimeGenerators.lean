module

public import GRHApex.Ankeny
public import Mathlib.NumberTheory.MulChar.Duality

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApex
noncomputable section
open GRHPillars

/-- A proper subgroup has a nontrivial character in its annihilator. -/
theorem separating_character {q : ℕ} [NeZero q]
    (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤) :
    ∃ χ : DirichletCharacter ℂ q, χ ≠ 1 ∧ ∀ u ∈ H, χ (u : ZMod q) = 1 := by
  let d := MulChar.subgroupOrderIsoSubgroupMulChar (ZMod q) ℂ
  obtain he | ⟨χ,hχ,hn⟩ := (d H).ofDual.bot_or_exists_ne_one
  · exact (hH ((map_eq_top_iff d).mp he)).elim
  · exact ⟨χ,hn,MulChar.mem_subgroupOrderIsoSubgroupMulChar_iff.mp hχ⟩

/-- Any proper subgroup of the unit group misses a small prime unit. -/
theorem prime_outside_subgroup (hg : PrimitiveGRH) (q : ℕ) (hq : 2 ≤ q)
    (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤) :
    ∃ p : ℕ, p.Prime ∧ ∃ h : p.Coprime q, ZMod.unitOfCoprime p h ∉ H ∧
      (p:ℝ) ≤ 2 * 10^36 * Real.log (3 * (q:ℝ))^2 := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨χ,hn,he⟩ := separating_character H hH
  obtain ⟨p,hp,hp0,hp1,hb⟩ := ankeny hg q hq χ hn
  have hc := (ZMod.isUnit_iff_coprime p q).mp (MulChar.apply_ne_zero_iff.mp hp0)
  refine ⟨p,hp,hc,?_,hb⟩
  intro hm
  exact hp1 (he _ hm)

/-- The actual set of small prime units, with primes dividing q excluded. -/
def smallPrimeUnits (q : ℕ) : Set (ZMod q)ˣ :=
  {u | ∃ p : ℕ, p.Prime ∧ p.Coprime q ∧ (u : ZMod q) = p ∧
    (p:ℝ) ≤ 2 * 10^36 * Real.log (3 * (q:ℝ))^2}

theorem prime_generators (hg : PrimitiveGRH) (q : ℕ) (hq : 2 ≤ q) :
    Subgroup.closure (smallPrimeUnits q) = ⊤ := by
  by_contra h
  obtain ⟨p,hp,hc,hn,hb⟩ := prime_outside_subgroup hg q hq _ h
  exact hn (Subgroup.subset_closure (show ZMod.unitOfCoprime p hc ∈ smallPrimeUnits q from
    ⟨p,hp,hc,ZMod.coe_unitOfCoprime p hc,hb⟩))

/-- An integer is divisible by the order of a character exactly when it
is divisible by the order of every value on the small prime units. -/
theorem character_order_dvd (hg : PrimitiveGRH) (q : ℕ) (hq : 2 ≤ q)
    (χ : DirichletCharacter ℂ q) (k : ℕ) :
    orderOf χ ∣ k ↔ ∀ p : ℕ, p.Prime → p.Coprime q →
      (p:ℝ) ≤ 2 * 10^36 * Real.log (3 * (q:ℝ))^2 → orderOf (χ p) ∣ k := by
  rw [orderOf_dvd_iff_pow_eq_one]
  constructor
  · intro h p _ hc _
    rw [orderOf_dvd_iff_pow_eq_one, ← ZMod.coe_unitOfCoprime p hc,
      ← MulChar.pow_apply_coe, h, MulChar.one_apply_coe]
  · intro h
    by_contra hn
    obtain ⟨p,hp,hp0,hp1,hb⟩ := ankeny hg q hq (χ ^ k) hn
    have hc := (ZMod.isUnit_iff_coprime p q).mp (MulChar.apply_ne_zero_iff.mp hp0)
    have he := orderOf_dvd_iff_pow_eq_one.mp (h p hp hc hb)
    apply hp1
    rw [← ZMod.coe_unitOfCoprime p hc, MulChar.pow_apply_coe, ZMod.coe_unitOfCoprime, he]

end
end GRHApex
