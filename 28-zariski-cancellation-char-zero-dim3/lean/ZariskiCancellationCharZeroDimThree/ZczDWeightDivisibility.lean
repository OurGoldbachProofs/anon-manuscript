import ZariskiCancellationCharZeroDimThree.ZczDOrbit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree.Danielewski

variable {k : Type} [Field k] [CharZero k]

theorem positive_orbit_divides {a : A₂ k} {p : Polynomial (A₂ k)}
    (hp : ∀ t : kˣ, scalar (A₂ k) t * p.eval (scalar (A₂ k) t) = dilate t a) :
    x₂ k ∣ a := by
  let : IsDomain (A₂ k) := surface_domain k 2
  obtain ⟨m, hm⟩ := weight_bounds a
  obtain ⟨q, hq, hx, _⟩ := hm m le_rfl
  have eq : q = Polynomial.X ^ (m+1) * p := by
    apply scalar_ext (k := k)
    intro t
    rw [hq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, pow_succ, mul_assoc, hp]
  have hcoeff (i : ℕ) : x₂ k ∣ p.coeff i := by
    have he := hx (i+(m+1)) (by omega)
    rw [eq, Polynomial.coeff_X_pow_mul] at he
    exact he
  have h1 := hp 1
  rw [scalar_one, one_mul, dilate_one, AlgHom.id_apply] at h1
  rw [← h1, Polynomial.eval_eq_sum_range]
  exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (hcoeff i) _

theorem negative_orbit_divides {b : A₂ k} {p : Polynomial (A₂ k)} (e : ℕ)
    (hp : ∀ t : kˣ, p.eval (scalar (A₂ k) t) = scalar (A₂ k) t ^ (e+2) * dilate t b) :
    y₂ k ∣ p.eval 0 := by
  let : IsDomain (A₂ k) := surface_domain k 2
  obtain ⟨m, hm⟩ := weight_bounds b
  obtain ⟨q, hq, _, hy⟩ := hm (m+(e+2)) (Nat.le_add_right _ _)
  have eq : q = Polynomial.X ^ m * p := by
    apply scalar_ext (k := k)
    intro t
    rw [hq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, pow_add, hp, mul_assoc]
  have he := hy (0+m) (by omega)
  rw [eq, Polynomial.coeff_X_pow_mul, Polynomial.coeff_zero_eq_eval_zero] at he
  exact he

end ZariskiCancellationCharZeroDimThree.Danielewski
