import ZariskiCancellationCharZeroDimThree.ZczKEquation
import Mathlib.Algebra.MvPolynomial.Division

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Cubic

noncomputable section

variable {R : Type} [CommRing R] [IsDomain R]

theorem regularQuot (p h a : R) (hp : Prime p) (hn : ¬p ∣ h)
    (ha : h ∣ p*a) : h ∣ a := by
  obtain ⟨b,hb⟩ := ha
  have hb' : p ∣ b := (hp.dvd_or_dvd (show p ∣ h*b from ⟨a,hb.symm⟩)).resolve_left hn
  obtain ⟨b,rfl⟩ := hb'
  exact ⟨b, mul_left_cancel₀ hp.ne_zero (by rw [hb, mul_left_comm])⟩

variable {k : Type} [Field k]

theorem regularBase (a : Three k) (ha : Charts.coord (eqn k) 0 * a = 0) : a = 0 := by
  have hn : ¬ (MvPolynomial.X 0 : MvPolynomial (Fin 4) k) ∣ eqn k := by
    rintro ⟨p,hp⟩
    let v : Fin 4 → k := fun i => if i = 2 then 1 else 0
    have h := congrArg (MvPolynomial.aeval (R := k) v) hp
    simp [eqn, v] at h
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
  change Ideal.Quotient.mk _ (MvPolynomial.X (0 : Fin 4)) * Ideal.Quotient.mk _ p = 0 at ha
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at ha
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr
    (regularQuot _ _ _ MvPolynomial.prime_X hn ha))

theorem regularX (a : A k) (ha : x k * a = 0) : a = 0 := by
  ext i
  have h := congrArg (fun p : A k => p.coeff i) ha
  change (Polynomial.C (Charts.coord (eqn k) 0) * a).coeff i = (0 : A k).coeff i at h
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_zero] at h
  exact (regularBase _ h).trans (Polynomial.coeff_zero _).symm

theorem cancelX (n : ℕ) (a b : A k) (h : x k^n*a = x k^n*b) : a = b := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ', mul_assoc, mul_assoc] at h
    apply ih
    exact sub_eq_zero.mp (regularX _ (by rw [mul_sub, h, sub_self]))

end

end ZariskiCancellationCharZeroDimThree.Cubic
