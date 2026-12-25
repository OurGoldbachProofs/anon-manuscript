import AlgebraicLifting.Intersection.SeriesSpecialization
import AlgebraicLifting.MixedVolume.RowDimension

/-! # Independence of polynomial representatives under deformation -/
noncomputable section
namespace AlgebraicLifting.Intersection
open MixedVolume MvPolynomial Finset Module
open scoped nonZeroDivisors

variable {B V K ι : Type} [Fintype B] [Field K]

/-- A relation over the fraction field can be cleared and divided by
the parameter repeatedly. It suffices to exclude nonzero constant terms. -/
theorem independent_of_constant [AddCommGroup V] [Module (GenericField K) V]
    (v : B → V)
    (h : ∀ c : B → PowerSeries K, (∑ b, extendSeries K (c b) • v b) = 0 →
      ∀ b, PowerSeries.constantCoeff (c b) = 0) :
    LinearIndependent (GenericField K) v := by
  have ht : extendSeries K PowerSeries.X ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr PowerSeries.X_ne_zero
  have hc (n : ℕ) (c : B → PowerSeries K) (he : (∑ b, extendSeries K (c b) • v b) = 0)
      (b : B) : PowerSeries.coeff n (c b) = 0 := by
    induction n generalizing c with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff]
      exact h c he b
    | succ n ih =>
      choose d hd using fun b => PowerSeries.X_dvd_iff.mpr (h c he b)
      rw [hd, PowerSeries.coeff_succ_X_mul]
      apply ih d
      apply (smul_eq_zero_iff_right ht).mp
      rw [smul_sum]
      simpa only [hd, map_mul, mul_smul] using he
  apply Fintype.linearIndependent_iff.mpr
  intro a ha b
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (PowerSeries K)⁰ univ a
  choose c he using fun i => show ∃ t, extendSeries K t = extendSeries K d.val * a i from
    by
      obtain ⟨t, h⟩ := hd i (mem_univ _)
      rw [Algebra.smul_def] at h
      exact ⟨t,h⟩
  have hz : (∑ i, extendSeries K (c i) • v i) = 0 := by
    simp only [he, mul_smul, ← smul_sum, ha, smul_zero]
  have hb : c b = 0 := PowerSeries.ext fun n => by rw [hc n c hz, map_zero]
  have e := he b
  rw [hb, map_zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (IsLocalization.map_units (GenericField K) d).ne_zero

theorem independent_modulo (J : Submodule (GenericField K) (MvPolynomial ι (GenericField K)))
    (p : B → MvPolynomial ι K)
    (h : ∀ c : B → PowerSeries K,
      MvPolynomial.map (extendSeries K) (∑ b, C (c b) * MvPolynomial.map PowerSeries.C (p b)) ∈ J →
      ∀ b, PowerSeries.constantCoeff (c b) = 0) :
    LinearIndependent (GenericField K) (fun b => J.mkQ (MvPolynomial.map (extendConstants K) (p b))) := by
  apply independent_of_constant
  intro c hc
  apply h c
  apply (Submodule.Quotient.mk_eq_zero J).mp
  rw [map_sum]
  simp only [map_mul, map_C, MvPolynomial.map_map]
  simp only [C_mul']
  change J.mkQ _ = 0
  rw [map_sum]
  simp only [map_smul]
  exact hc

theorem dimension_of_independent {L : Type} [Field L] {W J : Family ι L} {n : ι →₀ ℕ}
    (hfin : FiniteDimensional L (W n)) (hle : J ≤ W)
    (p : B → MvPolynomial ι L) (hp : ∀ b, p b ∈ W n)
    (hi : LinearIndependent L (fun b => (J n).mkQ (p b))) :
    Fintype.card B ≤ dimension W J n := by
  let T := (W n).map (J n).mkQ
  let v : B → T := fun b => ⟨_, p b, hp b, rfl⟩
  have hv : LinearIndependent L v := LinearIndependent.of_comp T.subtype hi
  have he := rank_on (W n) (J n).mkQ
  rw [Submodule.ker_mkQ, inf_eq_right.mpr (hle n)] at he
  have ht := hv.fintype_card_le_finrank
  unfold dimension
  unfold T at ht
  omega

end AlgebraicLifting.Intersection
