import AlgebraicLifting.MultiResultant.MinorDegree

/-! The integral greatest common divisor of all maximal minors. The proof
uses the individual variable degrees and an integral specialization of value one. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.MultiResultant

namespace Bi

open MvPolynomial Finset MixedVolume EffectiveNS.Biprojective

variable {d : Degrees}

theorem other_two (i : Fin 3) : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  fin_cases i
  · exact ⟨1,2,by decide⟩
  · exact ⟨0,2,by decide⟩
  exact ⟨0,1,by decide⟩

theorem factor_constant {p q : CoeffRing d} (hn : p * q ≠ 0)
    (h : ∀ u, (p * q).degreeOf u ≤ p.degreeOf u) : q = C (q.coeff 0) := by
  apply vars_eq_empty_iff_eq_C.mp
  apply eq_empty_of_forall_notMem
  intro u hu
  have h' := h u
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at h'
  exact (mem_vars_iff_degreeOf_ne_zero.mp hu) (by omega)

/-- A degree test for identifying determinantal formulas with the integral
resultant. The unit specialization also controls content at each rational prime. -/
theorem sign_of_degree (hd : ∀ i l, 0 < d i l) {q : CoeffRing d}
    (h : resultant d (meets_of_pos hd) ∣ q)
    (hdeg : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → ∀ f : Slot d i,
      q.degreeOf ⟨i,f⟩ ≤ d j 0 * d k 1 + d k 0 * d j 1)
    {c : Index d → ℤ} (hu : IsUnit (spec c q)) :
    q = resultant d (meets_of_pos hd) ∨ q = -resultant d (meets_of_pos hd) := by
  have hn : q ≠ 0 := by
    intro hq
    exact hu.ne_zero (by rw [hq,map_zero])
  have hb (u : Index d) : q.degreeOf u ≤ (resultant d (meets_of_pos hd)).degreeOf u := by
    obtain ⟨i,f⟩ := u
    obtain ⟨j,k,hij,hik,hjk⟩ := other_two i
    exact (hdeg i j k hij hik hjk f).trans (degree_lower hd i j k hij hik hjk f)
  obtain ⟨r,rfl⟩ := h
  have he := factor_constant hn hb
  rw [map_mul] at hu
  have hunit := (IsUnit.mul_iff.mp hu).2
  rw [he,spec,eval₂Hom_C] at hunit
  have hs : IsUnit (r.coeff 0) := by simpa using hunit
  rw [he]
  rcases Int.isUnit_iff.mp hs with h1|h1 <;> simp [h1]

local instance normalizeRing (d : Degrees) : NormalizedGCDMonoid (CoeffRing d) :=
  letI : StrongNormalizationMonoid (CoeffRing d) :=
    UniqueFactorizationMonoid.strongNormalizationMonoid
  UniqueFactorizationMonoid.toNormalizedGCDMonoid _

open scoped Classical

def minorGcd (d : Degrees) : CoeffRing d :=
  (univ : Finset (Rows d ↪ Cols d)).gcd fullMinor

theorem dvd_minorGcd (q : CoeffRing d) :
    q ∣ minorGcd d ↔ ∀ e : Rows d ↪ Cols d, q ∣ fullMinor e := by
  simp only [minorGcd,Finset.dvd_gcd_iff,mem_univ,forall_const]

theorem gcd_sign (hd : ∀ i l, 0 < d i l) :
    minorGcd d = resultant d (meets_of_pos hd) ∨
      minorGcd d = -resultant d (meets_of_pos hd) := by
  have h := (dvd_minorGcd (minorGcd d)).mp dvd_rfl
  exact sign_of_degree hd ((dvd_minorGcd _).mpr (resultant_dvd_minor _))
    (fun i j k hij hik hjk => degree_upper hd i j k hij hik hjk _ h) (unit_value hd _ h)

end Bi

open MvPolynomial EffectiveNS.Biprojective

/-- The universal divisibility characterization in the integral coefficient ring. -/
theorem bi_macaulay_gcd {d : Degrees} (hd : ∀ i j, 0 < d i j) (q : CoeffRing d) :
    q ∣ resultant d (meets_of_pos hd) ↔
      ∀ e : Rows d ↪ Cols d,
        q ∣ ((macaulay (X : Index d → CoeffRing d)).submatrix id e).det := by
  change _ ↔ ∀ e, q ∣ Bi.fullMinor e
  rw [← Bi.dvd_minorGcd]
  rcases Bi.gcd_sign hd with h|h <;> simp [h]

end AlgebraicLifting.MultiResultant
