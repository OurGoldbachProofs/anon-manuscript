module

public import Mathlib.Algebra.QuadraticAlgebra.Int
public import Mathlib.RingTheory.QuadraticAlgebra
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApex
noncomputable section
open NumberField NumberField.InfinitePlace

/-- The concrete field ℚ(√−d) for a positive natural d. -/
def ImaginaryField (d : ℕ) := QuadraticAlgebra ℚ (-(d:ℚ)) 0

namespace IQ

theorem neg_nonsquare (d : ℕ) [NeZero d] : ¬IsSquare (-(d:ℚ)) := by
  intro he
  exact (neg_lt_zero.mpr (Nat.cast_pos.mpr (NeZero.pos d) : (0:ℚ) < d)).not_ge he.nonneg

end IQ

variable (d : ℕ) [NeZero d]

instance : Field (ImaginaryField d) := by
  letI : Fact (¬ IsSquare (-(d:ℚ))) := ⟨IQ.neg_nonsquare d⟩
  exact inferInstanceAs (Field (QuadraticAlgebra ℚ (-(d:ℚ)) 0))

instance : NumberField (ImaginaryField d) := by
  let : Fact (¬ IsSquare (-(d:ℚ))) := ⟨IQ.neg_nonsquare d⟩
  exact NumberField.of_module_finite ℚ (QuadraticAlgebra ℚ (-(d:ℚ)) 0)

theorem imaginary_degree : Module.finrank ℚ (ImaginaryField d) = 2 :=
  QuadraticAlgebra.finrank_eq_two (-(d:ℚ)) 0

namespace IQ

/-- The sign of the discriminant determines the signature in degree two. -/
theorem totally_complex_of_negative (K : Type*) [Field K] [NumberField K]
    (h : Module.finrank ℚ K = 2) (hd : discr K < 0) : IsTotallyComplex K := by
  have hs := sign_discr K
  rw [Int.sign_eq_neg_one_of_neg hd] at hs
  have hn : nrComplexPlaces K ≠ 0 := by
    intro e
    rw [e,pow_zero] at hs
    norm_num at hs
  apply nrRealPlaces_eq_zero_iff.mp
  have hr := card_add_two_mul_card_eq_rank K
  omega

/-- Transfer the standard integral basis across the isomorphism of the
maximal quadratic order with the full integral closure. -/
theorem order_discriminant (a b : ℤ) (he : QuadraticAlgebra.discr a b = -(d:ℤ))
    (hd : Int.IsFundamentalDiscr (-(d:ℤ))) : discr (ImaginaryField d) = -(d:ℤ) := by
  let K := QuadraticAlgebra ℚ (a:ℚ) (b:ℚ)
  have ha : QuadraticAlgebra.discr (a:ℚ) (b:ℚ) = -(d:ℚ) := by
    rw [QuadraticAlgebra.discr_intCast,he,Int.cast_neg,Int.cast_natCast]
  let : Fact (¬ IsSquare (QuadraticAlgebra.discr (a:ℚ) (b:ℚ))) :=
    ⟨ha.symm ▸ neg_nonsquare d⟩
  let : NumberField K := NumberField.of_module_finite ℚ K
  let : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  have hf : Nonempty (K ≃ₐ[ℚ] ImaginaryField d) := by
    change Nonempty (K ≃ₐ[ℚ] QuadraticAlgebra ℚ (-(d:ℚ)) 0)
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

end IQ

/-- Every negative fundamental discriminant is realized by the indicated
field, including −3, −4 and all even fundamental discriminants. -/
theorem imaginary_discriminant (hd : Int.IsFundamentalDiscr (-(d:ℤ))) :
    discr (ImaginaryField d) = -(d:ℤ) :=
  IQ.order_discriminant d _ _
    (QuadraticAlgebra.discr_ediv_emod hd.emod_four_eq_zero_or_one) hd

theorem imaginary_totally_complex (hd : Int.IsFundamentalDiscr (-(d:ℤ))) :
    IsTotallyComplex (ImaginaryField d) :=
  IQ.totally_complex_of_negative _ (imaginary_degree d)
    (by rw [imaginary_discriminant d hd]; exact neg_lt_zero.mpr (Nat.cast_pos.mpr (NeZero.pos d)))

end
end GRHApex
