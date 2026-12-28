import ZariskiCancellationCharZeroDimThree.ZczJBounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Asanuma

variable {k : Type} [Field k]

theorem window_x : OrbitWindow (x k) 0 := by
  refine ⟨Polynomial.X * Polynomial.C (x k), fun u => ?_, fun i _ => ?_, fun i hi => ?_⟩
  · rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, pow_zero, one_mul, scale_x]
  · rw [Polynomial.coeff_mul_C]
    exact dvd_mul_left _ _
  · exact False.elim (Nat.not_lt_zero i hi)

theorem window_y : OrbitWindow (y k) 2 := by
  refine ⟨Polynomial.C (y k), fun u => ?_, fun i hi => ?_, fun i _ => ?_⟩
  · rw [Polynomial.eval_C, scale_y, ← mul_assoc, ← mul_pow,
      Danielewski.scalar_inverse, one_pow, one_mul]
  · rw [Polynomial.coeff_C, ite_eq_right (by omega)]
    exact dvd_zero _
  · rw [Polynomial.coeff_C]
    split
    · exact dvd_refl _
    · exact dvd_zero _

theorem orbit_window_exists (a : A k) : ∃ m : ℕ, OrbitWindow a m := by
  refine inductionA k (fun b => ∃ m : ℕ, OrbitWindow b m) ?_ ⟨0, window_x⟩
    ⟨2, window_y⟩ ⟨0, window_invariant scale_z 0⟩ ⟨0, window_invariant scale_t 0⟩ ?_ ?_ a
  · intro c
    exact ⟨0, window_invariant (fun u => (scale u).commutes c) 0⟩
  · rintro b c ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨max m n, window_add (window_shift hm (le_max_left _ _))
      (window_shift hn (le_max_right _ _))⟩
  · rintro b c ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨m + n, window_mul hm hn⟩

theorem weight_orbit (a : A k) :
    ∃ n : ℕ, Danielewski.Extends fun u : kˣ => Danielewski.scalar (A k) u ^ n * scale u a := by
  obtain ⟨n, p, hp, _, _⟩ := orbit_window_exists a
  exact ⟨n, p, hp⟩

end ZariskiCancellationCharZeroDimThree.Asanuma
