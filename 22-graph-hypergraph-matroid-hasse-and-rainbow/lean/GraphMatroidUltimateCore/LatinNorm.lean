import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The determinant of the nonconstant modes, defined over the coefficient ring. -/

namespace GraphMatroidUltimate

open Polynomial

noncomputable section

variable {R : Type*} [CommRing R]

/-- No choice of a splitting ring is needed in this definition. -/
def latinNorm (p : ℕ) (f : R[X]) : R :=
  resultant (cyclotomic p R) f (p - 1) f.natDegree

theorem latinNorm_map {S : Type*} [CommRing S] (h : R →+* S) (p : ℕ) (f : R[X]) :
    h (latinNorm p f) = resultant (cyclotomic p S) (f.map h) (p - 1) f.natDegree := by
  rw [latinNorm, ← resultant_map_map, map_cyclotomic]

variable {p : ℕ} [hp : Fact p.Prime]

theorem latinNorm_mod {S : Type*} [CommRing S] [CharP S p] (h : R →+* S) (f : R[X]) :
    h (latinNorm p f) = (h (f.eval 1)) ^ (p - 1) := by
  have hφ : cyclotomic p S = (X - C 1) ^ (p - 1) := by
    simpa only [one_mul, cyclotomic_one, map_one] using
      (cyclotomic_mul_prime_eq_pow_of_not_dvd S (p := p) hp.out.not_dvd_one)
  rw [latinNorm_map, hφ, resultant_X_sub_C_pow_left _ _ _ _ natDegree_map_le,
    eval_map, ← map_one h, ← eval₂_at_apply]

/-- In particular applies to a determinant polynomial over a multivariate integer ring. -/
theorem latinNorm_integral (p : ℕ) [hp' : Fact p.Prime] (f : R[X]) :
    ∃ r : R, latinNorm p f = f.eval 1 ^ (p - 1) + (p : R) * r := by
  let I : Ideal R := Ideal.span {(p : R)}
  let h := Ideal.Quotient.mk I
  have he : h (latinNorm p f) = h (f.eval 1 ^ (p - 1)) := by
    rcases subsingleton_or_nontrivial (R ⧸ I) with htr | htr
    · exact Subsingleton.elim _ _
    have : CharP (R ⧸ I) p := by
      rw [CharP.charP_iff_prime_eq_zero hp'.out, ← map_natCast h]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rw [map_pow, latinNorm_mod]
  have hv : latinNorm p f - f.eval 1 ^ (p - 1) ∈ I :=
    Ideal.Quotient.eq_zero_iff_mem.mp ((map_sub h _ _).trans (sub_eq_zero.mpr he))
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hv
  exact ⟨r, (sub_eq_iff_eq_add'.mp hr)⟩

theorem latinNorm_roots {S : Type*} [CommRing S] [IsDomain S] {ζ : S}
    (hz : IsPrimitiveRoot ζ p) (h : R →+* S) (f : R[X]) :
    h (latinNorm p f) = ∏ a ∈ primitiveRoots p S, eval a (f.map h) := by
  rw [latinNorm_map, ← Nat.totient_prime hp.out, ← natDegree_cyclotomic p S,
    cyclotomic_eq_prod_X_sub_primitiveRoots hz, resultant_prod_left _ _ _ _ _ natDegree_map_le]
  · simp only [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ natDegree_map_le]
  · simp

theorem latinNorm_powers {S : Type*} [CommRing S] [IsDomain S] {ζ : S}
    (hz : IsPrimitiveRoot ζ p) (h : R →+* S) (f : R[X]) :
    h (latinNorm p f) = ∏ j ∈ Finset.Ico 1 p, eval (ζ ^ j) (f.map h) := by
  rw [latinNorm_roots hz]
  symm
  refine Finset.prod_bij (fun i _ => ζ ^ i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    obtain ⟨hi, hl⟩ := Finset.mem_Ico.mp hi
    rw [mem_primitiveRoots hp.out.pos]
    exact hz.pow_of_coprime _ ((hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hi hl)).symm)
  · intro i hi j hj hij
    exact hz.pow_inj (Finset.mem_Ico.mp hi).2 (Finset.mem_Ico.mp hj).2 hij
  · intro a ha
    rw [mem_primitiveRoots hp.out.pos, hz.isPrimitiveRoot_iff] at ha
    obtain ⟨i, hi, hc, he⟩ := ha
    refine ⟨i, Finset.mem_Ico.mpr ⟨?_, hi⟩, he⟩
    exact Nat.pos_of_ne_zero fun h0 => hp.out.ne_one (by simpa [h0] using hc)

theorem latinNorm_expansion {S : Type*} [CommRing S] [IsDomain S] {ζ : S}
    (hz : IsPrimitiveRoot ζ p) (h : R →+* S) (f : R[X]) :
    ∃ r : R, (∏ j ∈ Finset.Ico 1 p, eval (ζ ^ j) (f.map h)) =
      h (f.eval 1 ^ (p - 1) + (p : R) * r) := by
  obtain ⟨r, hr⟩ := latinNorm_integral p f
  exact ⟨r, (latinNorm_powers hz h f).symm.trans (congrArg h hr)⟩

end

end GraphMatroidUltimate
