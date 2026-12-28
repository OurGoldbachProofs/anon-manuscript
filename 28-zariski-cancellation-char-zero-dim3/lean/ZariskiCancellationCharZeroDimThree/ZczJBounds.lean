import ZariskiCancellationCharZeroDimThree.ZczJDilate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Asanuma

variable {k : Type} [Field k]

/-- After clearing m inverse powers of the parameter, coefficients
strictly above m belong to (x) and those strictly below m to (y). -/
def OrbitWindow (a : A k) (m : ℕ) : Prop :=
  ∃ p : Polynomial (A k), (∀ u : kˣ, p.eval (Danielewski.scalar (A k) u) =
    Danielewski.scalar (A k) u ^ m * scale u a) ∧
      (∀ i, m < i → x k ∣ p.coeff i) ∧ (∀ i, i < m → y k ∣ p.coeff i)

theorem window_add {a b : A k} {m : ℕ}
    (ha : OrbitWindow a m) (hb : OrbitWindow b m) : OrbitWindow (a + b) m := by
  obtain ⟨p, hp, px, py⟩ := ha
  obtain ⟨q, hq, qx, qy⟩ := hb
  refine ⟨p + q, fun u => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [Polynomial.eval_add, hp, hq, map_add, mul_add]
  · rw [Polynomial.coeff_add]
    exact dvd_add (px i hi) (qx i hi)
  · rw [Polynomial.coeff_add]
    exact dvd_add (py i hi) (qy i hi)

theorem window_mul {a b : A k} {m n : ℕ}
    (ha : OrbitWindow a m) (hb : OrbitWindow b n) : OrbitWindow (a * b) (m + n) := by
  obtain ⟨p, hp, px, py⟩ := ha
  obtain ⟨q, hq, qx, qy⟩ := hb
  refine ⟨p * q, fun u => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [Polynomial.eval_mul, hp, hq, map_mul, pow_add]
    ring
  · rw [Polynomial.coeff_mul]
    apply Finset.dvd_sum
    intro j hj
    have he := Finset.mem_antidiagonal.mp hj
    by_cases h : m < j.1
    · exact dvd_mul_of_dvd_left (px _ h) _
    · exact dvd_mul_of_dvd_right (qx _ (by omega)) _
  · rw [Polynomial.coeff_mul]
    apply Finset.dvd_sum
    intro j hj
    have he := Finset.mem_antidiagonal.mp hj
    by_cases h : j.1 < m
    · exact dvd_mul_of_dvd_left (py _ h) _
    · exact dvd_mul_of_dvd_right (qy _ (by omega)) _

theorem window_invariant {a : A k} (h : ∀ u : kˣ, scale u a = a) (m : ℕ) :
    OrbitWindow a m := by
  refine ⟨Polynomial.X ^ m * Polynomial.C a, fun u => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, h]
  · rw [Polynomial.coeff_mul_C, Polynomial.coeff_X_pow, ite_eq_right hi.ne', zero_mul]
    exact dvd_zero _
  · rw [Polynomial.coeff_mul_C, Polynomial.coeff_X_pow, ite_eq_right hi.ne, zero_mul]
    exact dvd_zero _

theorem window_shift {a : A k} {n m : ℕ} (ha : OrbitWindow a n) (hm : n ≤ m) :
    OrbitWindow a m := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  simpa only [mul_one] using window_mul ha
    (window_invariant (a := (1 : A k)) (fun u => map_one (scale u)) r)

end ZariskiCancellationCharZeroDimThree.Asanuma
