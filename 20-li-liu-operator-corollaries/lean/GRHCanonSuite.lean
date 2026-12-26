module

public import GRHApexSuite
public import GRHCanon.PolyaVinogradov
public import GRHCanon.PrimitiveRoot
public import GRHCanon.QuadraticSplitting
public import GRHCanon.TernarySharper

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHCanon
noncomputable section
open GRHPillars GRHApex GRHDeep NumberField Real
open scoped Classical

/-- In a quadratic field a prime with nontrivial, nonzero character
has no ideal of that absolute norm, and conversely. -/
theorem inert_iff (K : Type*) [Field K] [NumberField K] (h : Module.finrank ℚ K = 2)
    {d : ℕ} (hd : discr K = -(d:ℤ)) {χ : DirichletCharacter ℂ d}
    (hc : ∀ p : ℕ, p.Prime → χ p = (primeSymbol (-(d:ℤ)) p : ℂ))
    (p : ℕ) (hp : p.Prime) :
    (IQ.ideals K p).ncard = 0 ↔ χ p ≠ 0 ∧ χ p ≠ 1 := by
  have hi : ((IQ.ideals K p).ncard : ℂ) = 1 + χ p := by
    rw [hc p hp,← hd]
    exact prime_ideal_count K h p hp
  rw [← Nat.cast_eq_zero (R := ℂ),hi,hc p hp]
  rcases Splitting.values (-(d:ℤ)) p with he|he|he <;> norm_num [he]

/-- The same numerical cutoff works for the least inert and least split
rational primes. Here minimality is taken over the actual ideal counts. -/
theorem least_inert_intrinsic (hg : PrimitiveGRH) (K : Type*) [Field K] [NumberField K]
    [IsTotallyComplex K] (h : Module.finrank ℚ K = 2) :
    ∃ p : ℕ, IsLeast {r : ℕ | r.Prime ∧ (IQ.ideals K r).ncard = 0} p ∧
      p.Coprime (discr K).natAbs ∧
      (p:ℝ) ≤ 2 * 10^32 * log (3 * ((discr K).natAbs:ℝ))^2 := by
  have hd := IQ.negative_discr K h
  have h2 := (IQ.discr_size K h hd).1
  have : NeZero (discr K).natAbs := ⟨by omega⟩
  obtain ⟨χ,hχ,hc,_,_⟩ := imaginary_quadratic_zeta K h hd
  obtain ⟨p,hp,hm,hb⟩ := ankeny_sharper hg _ h2 χ hχ
  refine ⟨p,⟨⟨hp,(inert_iff K h hd hc p hp).mpr hm.1⟩,?_⟩,
    (ZMod.isUnit_iff_coprime _ _).mp (MulChar.apply_ne_zero_iff.mp hm.1.1),hb⟩
  exact fun r hr => hm.2 ((inert_iff K h hd hc r hr.1).mp hr.2)

/-- The ramified term cancels in the signed discrepancy. -/
theorem split_inert_difference (hg : PrimitiveGRH) (d : ℕ) [NeZero d]
    (hd : Int.IsFundamentalDiscr (-(d:ℤ))) (x : ℝ) (hx : 4 ≤ x) :
    |((splitPrimes (ImaginaryField d) x).card : ℝ) -
      ((inertPrimes (ImaginaryField d) x).card : ℝ)| ≤ 10^17 * √x * log (3 * (d:ℝ) * x) := by
  obtain ⟨χ,hχ,hc,_,_⟩ := fundamental_zeta d hd
  obtain ⟨hs,hi⟩ := Splitting.identities _ (imaginary_degree d) (imaginary_discriminant d hd) χ hc x
  refine le_trans ?_ ((Complex.abs_re_le_norm _).trans (prime_character_sum hg χ hχ hx))
  exact le_of_eq (congrArg abs (by linarith only [hs,hi]))

/-- At prime discriminant -p, a prime primitive root modulo p is
simultaneously inert in the imaginary quadratic field. -/
theorem inert_primitive_root (hg : PrimitiveGRH) (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    ∃ r : ℕ, r.Prime ∧ IsPrimitiveRoot (r : ZMod p) (p-1) ∧
      (IQ.ideals (ImaginaryField p) r).ncard = 0 ∧
      (r:ℝ) ≤ 2 * 10^600 * ((p-1).primeFactors.card + 1:ℝ)^6 * log (3 * (p:ℝ))^2 := by
  have hd : Int.IsFundamentalDiscr (-(p:ℤ)) := by
    refine Int.isFundamentalDiscr_iff_squarefree.mpr (Or.inl ⟨by omega,?_⟩)
    rw [← Int.squarefree_natAbs, Int.natAbs_neg, Int.natAbs_natCast]
    exact (@Fact.out p.Prime _).squarefree
  obtain ⟨χ,hχ,hc,_,_⟩ := fundamental_zeta p hd
  obtain ⟨r,hr,hu,hb⟩ := prime_primitive_root hg p
  have : NeZero (p-1) := ⟨by omega⟩
  refine ⟨r,hr,hu,(inert_iff _ (imaginary_degree p) (imaginary_discriminant p hd) hc r hr).mpr
    ⟨MulChar.apply_ne_zero_iff.mpr (isUnit_iff_ne_zero.mpr (hu.ne_zero (by omega))),?_⟩,hb⟩
  intro he
  apply hχ
  apply MulChar.ext
  intro a
  obtain ⟨i,_,hi⟩ := hu.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one a.ne_zero)
  rw [MulChar.one_apply_coe, ← hi,map_pow,he,one_pow]

end
end GRHCanon
