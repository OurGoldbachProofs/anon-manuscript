import ZariskiCancellationCharZeroDimThree.ZczLSliceEval
import ZariskiCancellationCharZeroDimThree.ZczLIntegral

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k A : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A]
variable {D : Derivation k A A} {s : A}

/-- A slice satisfies no polynomial relation over the kernel. Local
nilpotence is unnecessary for this direction. -/
theorem slice_eval_injective (hs : D s = 1) :
    Function.Injective (Polynomial.aeval (R := lndKer D) s) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (Polynomial.derivative^[n]) p = 0 :=
    ⟨p.natDegree + 1, Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_self _)⟩
  induction n generalizing p with
  | zero => exact hn
  | succ n ih =>
    have hd : p.derivative = 0 := ih _
      (by rw [← slice_chain hs, hp, map_zero]) hn
    have hc := lnd_polynomial_constant k _ hd
    rw [hc, Polynomial.aeval_C, Subalgebra.algebraMap_apply] at hp
    exact hc.trans (by rw [show p.coeff 0 = 0 from Subtype.ext hp, map_zero])

/-- Lift an antiderivative from the kernel polynomial algebra and correct
its constant term. This is the constructive step in the slice theorem. -/
theorem slice_eval_surjective (hD : IsLND D) (hs : D s = 1) :
    Function.Surjective (Polynomial.aeval (R := lndKer D) s) := by
  intro a
  obtain ⟨n, hn⟩ := hD a
  induction n generalizing a with
  | zero => exact ⟨0, (map_zero _).trans hn.symm⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih (D a) hn
    obtain ⟨q, hq⟩ := lnd_polynomial_primitive k _ p
    have hc : a - Polynomial.aeval s q ∈ lndKer D := by
      rw [mem_lndKer, map_sub, slice_chain hs, hq, hp, sub_self]
    refine ⟨Polynomial.C ⟨_, hc⟩ + q, ?_⟩
    rw [map_add, Polynomial.aeval_C, Subalgebra.algebraMap_apply]
    exact sub_add_cancel _ _

/-- Slice theorem for arbitrary algebras over a field of characteristic
zero. The inverse map evaluates at the slice. -/
noncomputable def sliceEquiv (hD : IsLND D) (hs : D s = 1) :
    A ≃ₐ[k] Polynomial (lndKer D) :=
  ((AlgEquiv.ofBijective (Polynomial.aeval (R := lndKer D) s)
    ⟨slice_eval_injective hs, slice_eval_surjective hD hs⟩).restrictScalars k).symm

theorem sliceEquiv_symm_apply (hD : IsLND D) (hs : D s = 1) (p : Polynomial (lndKer D)) :
    (sliceEquiv hD hs).symm p = Polynomial.aeval s p := rfl

theorem sliceEquiv_slice (hD : IsLND D) (hs : D s = 1) :
    sliceEquiv hD hs s = Polynomial.X := by
  apply (sliceEquiv hD hs).symm.injective
  rw [AlgEquiv.symm_apply_apply, sliceEquiv_symm_apply, Polynomial.aeval_X]

theorem sliceEquiv_constant (hD : IsLND D) (hs : D s = 1) (a : lndKer D) :
    sliceEquiv hD hs a = Polynomial.C a := by
  apply (sliceEquiv hD hs).symm.injective
  rw [AlgEquiv.symm_apply_apply, sliceEquiv_symm_apply, Polynomial.aeval_C]
  rfl

theorem sliceEquiv_derivative (hD : IsLND D) (hs : D s = 1) (a : A) :
    sliceEquiv hD hs (D a) = (sliceEquiv hD hs a).derivative := by
  apply (sliceEquiv hD hs).symm.injective
  rw [AlgEquiv.symm_apply_apply, sliceEquiv_symm_apply, ← slice_chain hs,
    ← sliceEquiv_symm_apply hD hs, AlgEquiv.symm_apply_apply]

end ZariskiCancellationCharZeroDimThree
