import LabuteMildnessAndTameGaloisSystems.LmtInterpolation
import LabuteMildnessAndTameGaloisSystems.LmtHilbertSeries

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {A J D K : Type} [Field K] [Fintype D]
variable {W : J → List A} {w : A → ℕ}

def quotientSeries (R : System W w D K) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (Module.finrank K (dualSlice R n) : ℤ)

theorem basis_count [Finite A] (R : System W w D K) (h : Separated W)
    (hw : ∀ a, 0 < w a) (n : ℕ) :
    Module.finrank K (dualSlice R n) = Nat.card (Slice w W n) := by
  have := slice_finite hw W n
  let := Fintype.ofFinite (Slice w W n)
  let e := LinearEquiv.ofBijective (restrictDual R n)
    ⟨restrict_injective R n,restrict_surjective R h n⟩
  rw [e.finrank_eq,Module.finrank_pi,Nat.card_eq_fintype_card]

def StronglyFree [Fintype A] [Fintype J] (R : System W w D K) : Prop :=
  denominator w W * quotientSeries R = 1

theorem anick_criterion [Fintype A] [Fintype J] (R : System W w D K)
    (h : Separated W) (hw : ∀ a, 0 < w a) : StronglyFree R := by
  have e : quotientSeries R = series w W := by
    apply PowerSeries.ext
    intro n
    rw [quotientSeries,series,PowerSeries.coeff_mk,PowerSeries.coeff_mk,basis_count R h hw]
  rw [StronglyFree,e]
  exact anick_series h hw

end LabuteMildnessAndTameGaloisSystems

end
