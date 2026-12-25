import Mathlib

/-! # Flatness in one formal parameter
Moving the uniformizer to the end of a regular sequence gives cancellation
in the quotient, including when the closed fiber is nonreduced. -/
noncomputable section
namespace AlgebraicLifting.Intersection
open RingTheory.Sequence
open scoped Pointwise

variable {R S : Type} [CommRing R] [CommRing S]

theorem regular_lift (π : R →+* S) (hs : Function.Surjective π)
    {t : R} (ht : IsSMulRegular R t) (hk : RingHom.ker π = Ideal.span {t})
    (l : List R) (h : RingTheory.Sequence.IsRegular S (l.map π)) :
    RingTheory.Sequence.IsRegular R (t :: l) := by
  rw [isRegular_cons_iff]
  refine ⟨ht, ?_⟩
  have he : t • (⊤ : Ideal R) = RingHom.ker π := by
    rw [hk, ← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top]
  let e := (Submodule.quotEquivOfEq _ _ he).toAddEquiv.trans
    (RingHom.quotientKerEquivOfSurjective hs).toAddEquiv
  refine (AddEquiv.isRegular_congr (e := e) ?_).mpr h
  apply List.forall₂_map_right_iff.mpr
  refine List.forall₂_same.mpr fun r _ x => ?_
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  rw [← map_smul]
  exact map_mul π r x

theorem parameter_cancel [IsLocalRing R] [IsNoetherianRing R]
    (π : R →+* S) (hs : Function.Surjective π)
    {t : R} (ht : IsSMulRegular R t) (hk : RingHom.ker π = Ideal.span {t})
    (l : List R) (h : RingTheory.Sequence.IsRegular S (l.map π))
    {a : R} {n : ℕ} (ha : t ^ n * a ∈ Ideal.ofList l) : a ∈ Ideal.ofList l := by
  have hr := (IsLocalRing.isRegular_of_perm (regular_lift π hs ht hk l h)
    (List.perm_append_comm (l₁ := [t]) (l₂ := l))).toIsWeaklyRegular
  rw [isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff,
    Ideal.smul_eq_mul, Ideal.mul_top] at hr
  let J := Ideal.ofList l
  apply (Submodule.Quotient.mk_eq_zero J).mp
  apply hr.2.pow n
  change t ^ n • J.mkQ a = t ^ n • (0 : R ⧸ J)
  rw [smul_zero, ← map_smul]
  exact (Submodule.Quotient.mk_eq_zero _).mpr ha

theorem series_cancel [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
    (l : List (PowerSeries R))
    (h : RingTheory.Sequence.IsRegular R (l.map PowerSeries.constantCoeff))
    {a : PowerSeries R} {n : ℕ} (ha : PowerSeries.X ^ n * a ∈ Ideal.ofList l) :
    a ∈ Ideal.ofList l := by
  refine parameter_cancel PowerSeries.constantCoeff PowerSeries.constantCoeff_surj
    (fun _ _ he => mul_left_cancel₀ PowerSeries.X_ne_zero he) ?_ l h ha
  exact Ideal.ext fun _ => by rw [RingHom.mem_ker, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]

end AlgebraicLifting.Intersection
