import ZariskiCancellationCharZeroDimThree.ZczJOrbit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Asanuma

variable {k : Type} [Field k] [CharP k 2] [Infinite k]

/-- Infinite-field interpolation on the punctured line, using all nonzero
scalars even when the prime subfield is finite. -/
theorem scalar_ext {p q : Polynomial (A k)}
    (h : ∀ u : kˣ, p.eval (Danielewski.scalar (A k) u) =
      q.eval (Danielewski.scalar (A k) u)) : p = q := by
  let : IsDomain (A k) := domain k
  have hi := ((Set.finite_singleton (0 : k)).infinite_compl).image
    ((algebraMap k (A k)).injective.injOn)
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.Infinite.mono _ hi
  rintro _ ⟨r, hr, rfl⟩
  exact h (Units.mk0 r (Set.mem_compl_singleton_iff.mp hr))

theorem positive_weight_power {a : A k} (n : ℕ)
    (h : ∀ u : kˣ, scale u a = Danielewski.scalar (A k) u ^ (n + 1) * a) :
    x k ∣ a := by
  obtain ⟨m, p, hp, hx, _⟩ := orbit_window_exists a
  have he : p = Polynomial.X ^ (m + (n + 1)) * Polynomial.C a := by
    apply scalar_ext
    intro u
    rw [hp, h, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, pow_add _ m, mul_assoc]
  have hd := hx (m + (n + 1)) (by omega)
  rw [he, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow, ite_eq_left rfl, one_mul] at hd
  exact hd

theorem positive_weight {a : A k}
    (h : ∀ u : kˣ, scale u a = Danielewski.scalar (A k) u * a) :
    x k ∣ a := by
  apply positive_weight_power 0
  intro u
  rw [pow_one, h]

theorem negative_weight {a : A k} (n : ℕ)
    (h : ∀ u : kˣ, scale u a = Danielewski.scalar (A k) u⁻¹ ^ (n + 1) * a) :
    y k ∣ a := by
  obtain ⟨m, hm⟩ := orbit_window_exists a
  obtain ⟨p, hp, _, hy⟩ := window_shift hm (Nat.le_add_right m (n + 1))
  have he : p = Polynomial.X ^ m * Polynomial.C a := by
    apply scalar_ext
    intro u
    rw [hp, h, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, pow_add, mul_assoc, ← mul_assoc (Danielewski.scalar (A k) u ^ (n + 1)),
      ← mul_pow, Danielewski.scalar_inverse, one_pow, one_mul]
  have hd := hy m (by omega)
  rw [he, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow, ite_eq_left rfl, one_mul] at hd
  exact hd

end ZariskiCancellationCharZeroDimThree.Asanuma
