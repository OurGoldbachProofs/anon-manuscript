import ZariskiCancellationCharZeroDimThree.ZczAStableCancellation
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k : Type*} [Field k]

theorem aeh_plane_dimension (k : Type*) [Field k] :
    ringKrullDim (MvPolynomial (Fin 2) k) = ↑(2 : ℕ∞) := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field, zero_add, Nat.card_fin]
  rfl

/-- A surjective endomorphism of a polynomial plane is an automorphism. -/
theorem aeh_plane_injective
    (g : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k) (hg : Function.Surjective g) :
    Function.Injective g := by
  apply (RingHom.injective_iff_ker_eq_bot g).mpr
  by_contra h
  obtain ⟨r, hr, hr0⟩ := (RingHom.ker g).ne_bot_iff.mp h
  have hdim := ringKrullDim_succ_le_of_surjective g.toRingHom hg
    (mem_nonZeroDivisors_of_ne_zero hr0) (RingHom.mem_ker.mp hr)
  rw [aeh_plane_dimension, ← WithBot.coe_one, ← WithBot.coe_add,
    WithBot.coe_le_coe] at hdim
  exact (by decide : ¬ (2 : ℕ∞) + 1 ≤ 2) hdim

/-- The kernel of a section of a plane polynomial has height one. -/
theorem aeh_plane_height (v : MvPolynomial (Fin 2) k →ₐ[k] Polynomial k)
    {f : MvPolynomial (Fin 2) k} (hf : v f = Polynomial.X) :
    (RingHom.ker v).height = 1 := by
  have hv : Function.Surjective v := by
    intro a
    refine ⟨Polynomial.aeval f a, ?_⟩
    rw [← Polynomial.aeval_algHom_apply, hf, Polynomial.aeval_X_left_apply]
  have hne : RingHom.ker v ≠ ⊥ := by
    intro h
    have e := (AlgEquiv.ofBijective v ⟨(RingHom.injective_iff_ker_eq_bot v).mpr h,
      hv⟩).toRingEquiv.ringKrullDim
    rw [aeh_plane_dimension, Polynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_field, zero_add, ← WithBot.coe_one, WithBot.coe_inj] at e
    exact (by decide : (2 : ℕ∞) ≠ 1) e
  let w := (Polynomial.aeval (0 : k)).comp v
  have hlt : RingHom.ker v < RingHom.ker w := by
    apply lt_of_le_of_ne
    · intro a h
      rw [RingHom.mem_ker, show w a = Polynomial.aeval (0 : k) (v a) by rfl,
        RingHom.mem_ker.mp h, map_zero]
    · intro h
      have hh : f ∈ RingHom.ker w := by
        rw [RingHom.mem_ker, show w f = Polynomial.aeval (0 : k) (v f) by rfl, hf,
          Polynomial.aeval_X]
      rw [← h, RingHom.mem_ker, hf] at hh
      exact Polynomial.X_ne_zero hh
  have : (RingHom.ker v).IsPrime := RingHom.ker_isPrime v
  have : (RingHom.ker w).IsPrime := RingHom.ker_isPrime w
  have hu := Ideal.height_le_ringKrullDim_of_isPrime (I := RingHom.ker w)
  rw [aeh_plane_dimension, WithBot.coe_le_coe] at hu
  have hb := (Ideal.height_add_one_le_of_lt_of_isPrime hlt).trans hu
  refine le_antisymm ((ENat.add_le_add_iff_right ENat.one_ne_top).mp ?_) ?_
  · exact hb
  · rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]
    exact hne

end ZariskiCancellationCharZeroDimThree
