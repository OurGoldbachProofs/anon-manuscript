import ZariskiCancellationCharZeroDimThree.ZczLPolynomial
import ZariskiCancellationCharZeroDimThree.ZczLInvariantMap

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k σ : Type*} [CommRing k]

theorem polynomial_constant_of_pderiv [CharZero k] [IsDomain k]
    (p : MvPolynomial σ k) (h : ∀ i : σ, MvPolynomial.pderiv i p = 0) :
    p = MvPolynomial.C (p.coeff 0) := by
  classical
  ext m
  rw [MvPolynomial.coeff_C]
  by_cases hm : m = 0
  · rw [hm, ite_eq_left rfl]
  rw [ite_eq_right (Ne.symm hm)]
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hm
  exact (mul_eq_zero.mp (pderiv_zero_coeff hi (h i))).resolve_right (Nat.cast_ne_zero.mpr hi)

/-- Even infinitely many variables are allowed. -/
theorem ML_polynomial [CharZero k] [IsDomain k] :
    ML k (MvPolynomial σ k) = ⊥ := by
  apply bot_unique
  intro p hp
  exact Algebra.mem_bot.mpr ⟨p.coeff 0, (polynomial_constant_of_pderiv p
    (fun i => mem_ML.mp hp _ (pderiv_isLND i))).symm⟩

theorem DK_polynomial [Nontrivial k] [Nontrivial σ] :
    DK k (MvPolynomial σ k) = ⊤ := by
  apply top_unique
  intro p htop
  clear htop
  induction p using MvPolynomial.induction_on with
  | C a => exact (DK k _).algebraMap_mem a
  | add _ _ hp hq => exact (DK k _).add_mem hp hq
  | mul_X _ i hp =>
    obtain ⟨j, hj⟩ := exists_ne i
    exact (DK k _).mul_mem hp (lndKer_le_DK (pderiv_ne_zero j) (pderiv_isLND j)
      (MvPolynomial.pderiv_X_of_ne hj.symm))

variable {A : Type*} [CommRing A] [Algebra k A]

theorem ML_obstruction (σ : Type*) [CharZero k] [IsDomain k] (h : ML k A ≠ ⊥) :
    ¬ Nonempty (A ≃ₐ[k] MvPolynomial σ k) :=
  fun ⟨e⟩ => h ((ML_bot_iff_of_equiv e).mpr ML_polynomial)

theorem DK_obstruction (σ : Type*) [Nontrivial k] [Nontrivial σ] (h : DK k A ≠ ⊤) :
    ¬ Nonempty (A ≃ₐ[k] MvPolynomial σ k) :=
  fun ⟨e⟩ => h ((DK_top_iff_of_equiv e).mpr DK_polynomial)

end ZariskiCancellationCharZeroDimThree
