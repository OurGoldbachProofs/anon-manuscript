module

/- Integral closure transport adapted from GRHApex.FundamentalField (Apache-2.0). -/
public import GRHApex.FundamentalField

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHSynthesis
noncomputable section
open NumberField NumberField.InfinitePlace
open NumberField.Units

/-- The condition d > 1 discards the trivial discriminant admitted by
the integer predicate. -/
theorem nonsquare {d : ℕ} (hd : Int.IsFundamentalDiscr (d:ℤ)) (hn : 1 < d) :
    ¬ IsSquare d := by
  rintro ⟨m,hm⟩
  have he := hd.eq_one_of_eq_sq_mul (m := m) (e := 1)
    (by rw [hm]; push_cast; ring) (by decide)
  rw [he,one_mul] at hm
  omega

def RealField (d : ℕ) (_ : Int.IsFundamentalDiscr (d:ℤ)) (_ : 1 < d) :=
  QuadraticAlgebra ℚ (d:ℚ) 0

variable (d : ℕ) (hd : Int.IsFundamentalDiscr (d:ℤ)) (hn : 1 < d)

instance : Field (RealField d hd hn) := by
  letI : Fact (¬ IsSquare (d:ℚ)) := ⟨mt Rat.isSquare_natCast_iff.mp (nonsquare hd hn)⟩
  exact inferInstanceAs (Field (QuadraticAlgebra ℚ (d:ℚ) 0))

instance : NumberField (RealField d hd hn) := by
  let : Fact (¬ IsSquare (d:ℚ)) := ⟨mt Rat.isSquare_natCast_iff.mp (nonsquare hd hn)⟩
  exact NumberField.of_module_finite ℚ (QuadraticAlgebra ℚ (d:ℚ) 0)

theorem real_degree : Module.finrank ℚ (RealField d hd hn) = 2 :=
  QuadraticAlgebra.finrank_eq_two (d:ℚ) 0

namespace RQ

theorem order_discriminant (a b : ℤ) (he : QuadraticAlgebra.discr a b = (d:ℤ))
    : discr (RealField d hd hn) = (d:ℤ) := by
  let K := QuadraticAlgebra ℚ (a:ℚ) (b:ℚ)
  have ha : QuadraticAlgebra.discr (a:ℚ) (b:ℚ) = (d:ℚ) := by
    rw [QuadraticAlgebra.discr_intCast,he,Int.cast_natCast]
  let : Fact (¬ IsSquare (QuadraticAlgebra.discr (a:ℚ) (b:ℚ))) :=
    ⟨ha.symm ▸ (mt Rat.isSquare_natCast_iff.mp (nonsquare hd hn))⟩
  let : NumberField K := NumberField.of_module_finite ℚ K
  let : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  have hf : Nonempty (K ≃ₐ[ℚ] RealField d hd hn) := by
    change Nonempty (K ≃ₐ[ℚ] QuadraticAlgebra ℚ (d:ℚ) 0)
    rw [← ha]
    exact ⟨QuadraticAlgebra.algEquivDiscrZero _ _⟩
  obtain ⟨f⟩ := hf
  have hc : Int.IsFundamentalDiscr (QuadraticAlgebra.discr a b) := he.symm ▸ hd
  let g : QuadraticAlgebra ℤ a b ≃ₐ[ℤ] 𝓞 K :=
    QuadraticAlgebra.Int.algEquivIntegralClosure hc
  let B := QuadraticAlgebra.basis a b
  rw [← NumberField.discr_eq_discr_of_algEquiv K f, ← discr_eq_discr K (B.map g.toLinearEquiv)]
  exact (Algebra.discr_eq_discr_of_algEquiv B g).symm.trans
    (Algebra.discr_quadraticAlgebra.trans he)

end RQ

theorem real_discriminant : discr (RealField d hd hn) = (d:ℤ) :=
  RQ.order_discriminant d hd hn _ _
    (QuadraticAlgebra.discr_ediv_emod hd.emod_four_eq_zero_or_one)

instance : IsTotallyReal (RealField d hd hn) := by
  let K := RealField d hd hn
  have h := real_degree d hd hn
  have hr := card_add_two_mul_card_eq_rank K
  have hs := sign_discr K
  have hp : 0 < discr K := by rw [real_discriminant]; omega
  rw [Int.sign_eq_one_of_pos hp] at hs
  apply nrComplexPlaces_eq_zero_iff.mp
  change nrComplexPlaces K = 0
  change Module.finrank ℚ K = 2 at h
  by_contra hc
  rw [show nrComplexPlaces K = 1 by omega, pow_one] at hs
  norm_num at hs

end
end GRHSynthesis
