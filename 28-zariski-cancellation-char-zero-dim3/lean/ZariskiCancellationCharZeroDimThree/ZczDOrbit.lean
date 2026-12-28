import ZariskiCancellationCharZeroDimThree.ZczDScaling

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree.Danielewski

variable {k : Type} [Field k]

/-- Clear the negative weights of an orbit by multiplying by a large power of
the parameter. Strictly positive weights lie in (x), strictly negative ones in (y). -/
def WeightBounds (a : A₂ k) (m : ℕ) : Prop :=
  ∃ p : Polynomial (A₂ k), (∀ t : kˣ, p.eval (scalar (A₂ k) t) =
      scalar (A₂ k) t ^ m * dilate t a) ∧
    (∀ i, m < i → x₂ k ∣ p.coeff i) ∧ (∀ i, i < m → y₂ k ∣ p.coeff i)

theorem weights_constant (c : k) (m : ℕ) : WeightBounds (algebraMap k (A₂ k) c) m := by
  refine ⟨Polynomial.X ^ m * Polynomial.C (algebraMap k (A₂ k) c), fun t => ?_,
    fun i hi => ?_, fun i hi => ?_⟩
  · rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      AlgHom.commutes]
  · rw [Polynomial.coeff_mul_C, Polynomial.coeff_X_pow, ite_eq_right hi.ne', zero_mul]
    exact dvd_zero _
  · rw [Polynomial.coeff_mul_C, Polynomial.coeff_X_pow, ite_eq_right hi.ne, zero_mul]
    exact dvd_zero _

theorem weights_add {a b : A₂ k} {m : ℕ} (ha : WeightBounds a m)
    (hb : WeightBounds b m) : WeightBounds (a+b) m := by
  obtain ⟨p, hp, hpx, hpy⟩ := ha
  obtain ⟨q, hq, hqx, hqy⟩ := hb
  refine ⟨p+q, fun t => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [Polynomial.eval_add, hp, hq, map_add, mul_add]
  · rw [Polynomial.coeff_add]
    exact dvd_add (hpx i hi) (hqx i hi)
  · rw [Polynomial.coeff_add]
    exact dvd_add (hpy i hi) (hqy i hi)

theorem weights_mul_x {a : A₂ k} {m : ℕ} (ha : WeightBounds a (m+1)) :
    WeightBounds (a*x₂ k) m := by
  obtain ⟨p, hp, _, hpy⟩ := ha
  refine ⟨p * Polynomial.C (x₂ k), fun t => ?_, fun i _ => ?_, fun i hi => ?_⟩
  · rw [Polynomial.eval_mul, Polynomial.eval_C, hp, map_mul, dilate_x, pow_succ]
    ring
  · rw [Polynomial.coeff_mul_C]
    exact dvd_mul_left _ _
  · rw [Polynomial.coeff_mul_C]
    exact dvd_mul_of_dvd_left (hpy i (Nat.lt_succ_of_lt hi)) _

theorem weights_mul_y {a : A₂ k} {m : ℕ} (ha : WeightBounds a m) :
    WeightBounds (a*y₂ k) (m+2) := by
  obtain ⟨p, hp, hpx, _⟩ := ha
  refine ⟨p * Polynomial.C (y₂ k), fun t => ?_, fun i hi => ?_, fun i _ => ?_⟩
  · rw [Polynomial.eval_mul, Polynomial.eval_C, hp, map_mul, dilate_y, pow_add]
    have h : scalar (A₂ k) t ^ 2 * scalar (A₂ k) t⁻¹ ^ 2 = 1 := by
      rw [← mul_pow, scalar_inverse, one_pow]
    calc
      _ = (scalar (A₂ k) t ^ 2 * scalar (A₂ k) t⁻¹ ^ 2) *
          (scalar (A₂ k) t ^ m * dilate t a * y₂ k) := by rw [h, one_mul]
      _ = _ := by ring
  · rw [Polynomial.coeff_mul_C]
    exact dvd_mul_of_dvd_left (hpx i (by omega)) _
  · rw [Polynomial.coeff_mul_C]
    exact dvd_mul_left _ _

theorem weights_mul_z {a : A₂ k} {m : ℕ} (ha : WeightBounds a m) :
    WeightBounds (a*z₂ k) m := by
  obtain ⟨p, hp, hpx, hpy⟩ := ha
  refine ⟨p * Polynomial.C (z₂ k), fun t => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [Polynomial.eval_mul, Polynomial.eval_C, hp, map_mul, dilate_z, mul_assoc]
  · rw [Polynomial.coeff_mul_C]
    exact dvd_mul_of_dvd_left (hpx i hi) _
  · rw [Polynomial.coeff_mul_C]
    exact dvd_mul_of_dvd_left (hpy i hi) _

theorem weight_bounds (a : A₂ k) : ∃ n : ℕ, ∀ m ≥ n, WeightBounds a m := by
  induction a using second_induction with
  | hC c => exact ⟨0, fun m _ => weights_constant c m⟩
  | hadd a b ha hb =>
    obtain ⟨n, hn⟩ := ha
    obtain ⟨r, hr⟩ := hb
    exact ⟨max n r, fun m hm => weights_add (hn m (le_trans (le_max_left n r) hm))
      (hr m (le_trans (le_max_right n r) hm))⟩
  | hx a ha =>
    obtain ⟨n, hn⟩ := ha
    exact ⟨n, fun m hm => weights_mul_x (hn _ (Nat.le_succ_of_le hm))⟩
  | hy a ha =>
    obtain ⟨n, hn⟩ := ha
    refine ⟨n+2, fun m hm => ?_⟩
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Nat.add_right_comm]
    exact weights_mul_y (hn _ (Nat.le_add_right _ _))
  | hz a ha =>
    obtain ⟨n, hn⟩ := ha
    exact ⟨n, fun m hm => weights_mul_z (hn m hm)⟩

end ZariskiCancellationCharZeroDimThree.Danielewski
