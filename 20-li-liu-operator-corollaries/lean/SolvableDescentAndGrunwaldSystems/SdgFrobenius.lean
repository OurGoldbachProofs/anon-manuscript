import SolvableDescentAndGrunwaldSystems.SdgLaurent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

variable {K : Type} [Field K] [Fintype K]

noncomputable def frobGap (K : Type) [Field K] [Fintype K] : MvPolynomial Unit K :=
  MvPolynomial.X () ^ Fintype.card K - MvPolynomial.X ()

theorem gap_vanishes (x : Unit → K) : MvPolynomial.eval x (frobGap K) = 0 := by
  simp [frobGap, FiniteField.pow_card]

theorem gap_degree (K : Type) [Field K] [Fintype K] :
    (frobGap K).degreeOf () = Fintype.card K := by
  have ho : 1 < Fintype.card K := Fintype.one_lt_card
  apply le_antisymm
  · exact (MvPolynomial.degreeOf_sub_le _ _ _).trans
      (by simp [MvPolynomial.degreeOf_X_self_pow, ho.le])
  · have he : frobGap K + MvPolynomial.X () = MvPolynomial.X () ^ Fintype.card K :=
      sub_add_cancel _ _
    have hb := MvPolynomial.degreeOf_add_le () (frobGap K) (MvPolynomial.X ())
    rw [he, MvPolynomial.degreeOf_X_self_pow, MvPolynomial.degreeOf_X_self] at hb
    exact (le_max_iff.mp hb).resolve_right (not_le.mpr ho)

theorem series_gap (K : Type) [Field K] [Fintype K] :
    MvPolynomial.aeval (fun _ => (HahnSeries.single (1 : ℤ) (1 : K) : LaurentSeries K))
      (frobGap K) ≠ 0 := by
  intro e
  have hc := congrArg (fun z : LaurentSeries K => z.coeff 1) e
  have h : (1 : ℤ) ≠ Fintype.card K := by
    have ho : 1 < Fintype.card K := Fintype.one_lt_card
    omega
  simp [frobGap, HahnSeries.single_pow, h] at hc

end SolvableDescentAndGrunwaldSystems
