import ZariskiCancellationCharZeroDimThree.ZczTDomain

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Rees

noncomputable section

variable (k : Type) [Field k]

/-- The central fiber is precisely the binomial modification. -/
def centralEquiv : (R k ⧸ Ideal.span {P k}) ≃ₐ[k] B k :=
  (Ideal.quotientEquivAlgOfEq k (spec_ideal k).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (spec_surj k))

theorem primeP : Prime (P k) := by
  have : IsDomain (B k) := domainB k
  apply (Ideal.span_singleton_prime (P_ne k)).mp
  rw [← spec_ideal]
  exact RingHom.ker_isPrime (spec k)

/-- The parameter does not divide any lift of a nonzero central-fiber element. -/
theorem parameter_not_dvd (r : R k) (hr : spec k r ≠ 0) : ¬ P k ∣ r :=
  (spec_ker k r).not.mp hr

theorem P_not_dvd_X : ¬ P k ∣ X k := parameter_not_dvd k _ (by rw [spec_X]; exact x_ne k)

theorem P_not_dvd_Y : ¬ P k ∣ Y k := parameter_not_dvd k _ (by rw [spec_Y]; exact y_ne k)

theorem P_not_dvd_Z : ¬ P k ∣ Z k := parameter_not_dvd k _ (by rw [spec_Z]; exact z_ne k)

theorem P_not_dvd_T : ¬ P k ∣ T k := parameter_not_dvd k _ (by rw [spec_T]; exact t_ne k)

end

end ZariskiCancellationCharZeroDimThree.Rees
