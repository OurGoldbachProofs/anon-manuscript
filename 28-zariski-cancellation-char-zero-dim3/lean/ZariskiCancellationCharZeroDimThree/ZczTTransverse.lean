import ZariskiCancellationCharZeroDimThree.ZczTHorizontal
import ZariskiCancellationCharZeroDimThree.ZczTCubicDomain
import ZariskiCancellationCharZeroDimThree.ZczKTransverse
import ZariskiCancellationCharZeroDimThree.ZczLCylinder

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Rees

noncomputable section

variable {k : Type} [Field k] [CharZero k]

theorem fixed_numerator_base {f : Cubic.Three k} {p : Cubic.P k} {n : ℕ}
    (hf : f ∈ ML k (Cubic.Three k))
    (hp : Cubic.ev k p = Cubic.x k ^ n * Polynomial.C f)
    (D : Cubic.Vec k (Cubic.A k)) (hD : IsLND (k := k) (A := Cubic.A k) D)
    (hx : D (Cubic.x k) = 0) (hw : D (Cubic.w k) = 0) :
    D (Cubic.ev k p) = 0 := by
  have : IsDomain (Cubic.Three k) := domainCubic k
  have hd : D (Polynomial.C f) = 0 :=
    fixed_horizontal (k := k) (S := Cubic.Three k) (D := D) hD hw hf
  rw [hp, D.leibniz, hd, D.leibniz_pow, hx, smul_zero, smul_zero, smul_zero,
    smul_zero, add_zero]

/-- An invariant of the threefold loses both transverse coordinates after
clearing x-powers. The third vanishing is purely vertical. -/
theorem base_transverse {f : Cubic.Three k} {p : Cubic.P k} {n : ℕ}
    (hf : f ∈ ML k (Cubic.Three k))
    (hp : Cubic.ev k p = Cubic.x k ^ n * Polynomial.C f) :
    ∀ j : Fin 4, j ≠ 0 → MvPolynomial.pderiv j p = 0 := by
  let : Infinite k := Infinite.of_injective (fun n : ℕ => (n : k)) Nat.cast_injective
  intro i hi
  apply Cubic.ev_inj
  rw [map_zero]
  fin_cases i
  · exact (hi rfl).elim
  · obtain ⟨D, hd, hx, hy, ht, hw⟩ := Cubic.shearY k
    have e := fixed_numerator_base hf hp D hd hx hw
    rw [Cubic.chain_ev, hx, hy, ht, hw, mul_zero, mul_zero, mul_zero,
      add_zero, add_zero, zero_add] at e
    exact Cubic.cancelX 2 _ 0 ((mul_comm (Cubic.x k ^ 2) _).trans (e.trans (mul_zero _).symm))
  · obtain ⟨D, hd, hx, hy, ht, hw⟩ := Cubic.shearT k
    have e := fixed_numerator_base hf hp D hd hx hw
    rw [Cubic.chain_ev, hx, hy, ht, hw, mul_zero, mul_zero, mul_zero,
      add_zero, zero_add, zero_add] at e
    exact Cubic.cancelX 2 _ 0 ((mul_comm (Cubic.x k ^ 2) _).trans (e.trans (mul_zero _).symm))
  · let D := verticalLnd k (Cubic.Three k)
    have hx : D (Cubic.x k) = 0 := Polynomial.derivative_C
    have hy : D (Cubic.y k) = 0 := Polynomial.derivative_C
    have ht : D (Cubic.t k) = 0 := Polynomial.derivative_C
    have hw : D (Cubic.w k) = 1 := Polynomial.derivative_X
    have hc : D (Polynomial.C f) = 0 := Polynomial.derivative_C
    have e := congrArg D hp
    rw [Cubic.chain_ev, hx, hy, ht, hw, mul_zero, mul_zero, mul_zero, mul_one,
      zero_add, zero_add, zero_add, D.leibniz, D.leibniz_pow, hx, hc, smul_zero,
      smul_zero, smul_zero, smul_zero, add_zero] at e
    exact e

end

end ZariskiCancellationCharZeroDimThree.Rees
