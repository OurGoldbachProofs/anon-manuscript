module

public import GRHSynthesisSuite
public import GRHSynthesisV2.Biquad
public import GRHSynthesisV2.Cyclo
public import GRHSynthesisV2.PV
public import GRHSynthesisV2.Root
public import GRHSynthesisV2.TernarySharper

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHSynthesisV2

noncomputable section
open GRHPillars GRHApex NumberField Real GRHSynthesis

/-- Real quadratic version of the inert generator in GRHSynthesisSuite (Apache-2.0). -/
theorem inert_primitive_root (hg : PrimitiveGRH) (p : ℕ) [Fact p.Prime] (hd : Int.IsFundamentalDiscr (p:ℤ)) :
    ∃ r : ℕ, r.Prime ∧ IsPrimitiveRoot (r : ZMod p) (p-1) ∧
      (IQ.ideals (RealField p hd (Fact.out : p.Prime).one_lt) r).ncard = 0 ∧
      (r:ℝ) ≤ 2 * 10^24 * ((p-1).primeFactors.card + 1:ℝ)^6 * log (3 * (p:ℝ))^2 := by
  have hn := (Fact.out : p.Prime).one_lt
  obtain ⟨χ,hχ,hc,_,_⟩ := fundamental_zeta p hd hn
  obtain ⟨r,hr,hu,hb⟩ := GRHSynthesisV2.prime_primitive_root hg p
  have : NeZero (p-1) := ⟨by omega⟩
  refine ⟨r,hr,hu,(inert_iff _ (real_degree p hd hn) (real_discriminant p hd hn) hc r hr).mpr
    ⟨MulChar.apply_ne_zero_iff.mpr (isUnit_iff_ne_zero.mpr (hu.ne_zero (by omega))),?_⟩,hb⟩
  intro he
  apply hχ
  apply MulChar.ext
  intro a
  obtain ⟨i,_,hi⟩ := hu.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one a.ne_zero)
  rw [MulChar.one_apply_coe, ← hi,map_pow,he,one_pow]

end
end GRHSynthesisV2
