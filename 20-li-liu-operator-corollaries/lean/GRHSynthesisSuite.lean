module

public import GRHCanonSuite
public import GRHSynthesis.RealLeast
public import GRHSynthesis.RealSplitting
public import GRHSynthesis.CyclotomicResidue
public import GRHSynthesis.OddValue
public import GRHSynthesis.PolyaVinogradov
public import GRHSynthesis.PrimitiveRoot
public import GRHSynthesis.TernarySharper

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHSynthesis
noncomputable section
open GRHPillars GRHApex NumberField Real

/-- Bounds on the character with the same prime values and the same
residue as in the ideal-norm factorization. -/
theorem real_L_bounds (hg : PrimitiveGRH) (d : ℕ) [NeZero d]
    (hd : Int.IsFundamentalDiscr (d:ℤ)) (hn : 1 < d) :
    let l := log (log (3 * (d:ℝ)))
    ∃ χ : DirichletCharacter ℂ d, χ ≠ 1 ∧
      (∀ p : ℕ, p.Prime → χ p = (GRHDeep.primeSymbol (d:ℤ) p : ℂ)) ∧
      χ.LFunction 1 = (dedekindZeta_residue (RealField d hd hn) : ℂ) ∧
      1/(400*l) ≤ (χ.LFunction 1).re ∧ (χ.LFunction 1).re ≤ 400*l := by
  obtain ⟨χ,hχ,hc,_,he⟩ := fundamental_zeta d hd hn
  exact ⟨χ,hχ,hc,he,by rw [he,Complex.ofReal_re]; exact (real_class_number_bounds d hd hn hg).1⟩

/-- Real quadratic version of the inert generator in GRHCanonSuite (Apache-2.0). -/
theorem inert_primitive_root (hg : PrimitiveGRH) (p : ℕ) [Fact p.Prime] (hd : Int.IsFundamentalDiscr (p:ℤ)) :
    ∃ r : ℕ, r.Prime ∧ IsPrimitiveRoot (r : ZMod p) (p-1) ∧
      (IQ.ideals (RealField p hd (Fact.out : p.Prime).one_lt) r).ncard = 0 ∧
      (r:ℝ) ≤ 2 * 10^200 * ((p-1).primeFactors.card + 1:ℝ)^6 * log (3 * (p:ℝ))^2 := by
  have hn := (Fact.out : p.Prime).one_lt
  obtain ⟨χ,hχ,hc,_,_⟩ := fundamental_zeta p hd hn
  obtain ⟨r,hr,hu,hb⟩ := prime_primitive_root hg p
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
end GRHSynthesis
