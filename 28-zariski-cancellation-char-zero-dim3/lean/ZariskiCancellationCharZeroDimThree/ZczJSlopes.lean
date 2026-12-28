import ZariskiCancellationCharZeroDimThree.ZczJExpansion

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Asanuma

variable {k : Type} [Field k] [CharP k 2] [Infinite k]
variable {N : ℕ} {p : Polynomial (A k)} {a : A k}

theorem front_y (hN : 0 < N) (j : ℕ)
    (hp : ∀ u : kˣ, p.eval (Danielewski.scalar (A k) u) =
      Danielewski.scalar (A k) u ^ (2 * N + j) * scale (u ^ N) a) :
    y k ∣ p.eval 0 := by
  obtain ⟨m, q, hq, _, hy⟩ := orbit_window_exists a
  have he := orbit_expand_identity (N := N) (r := 0) (s := 2 * N + j) (p := p) hq
    (fun u => by rw [pow_zero, one_mul, hp])
  rw [← Polynomial.coeff_zero_eq_eval_zero]
  by_cases h : p.coeff 0 = 0
  · rw [h]; exact dvd_zero _
  obtain ⟨i, hi, hc⟩ := orbit_expand_index hN he h
  rw [hc]
  exact hy i ((Nat.mul_lt_mul_left hN).mp (by omega))

theorem front_x (hN : 0 < N)
    (hp : ∀ u : kˣ, Danielewski.scalar (A k) u ^ N * p.eval (Danielewski.scalar (A k) u) =
      scale (u ^ N) a) : x k ∣ a := by
  obtain ⟨m, q, hq, hx, _⟩ := orbit_window_exists a
  have he := orbit_expand_identity (N := N) (r := N) (s := 0) (p := p) hq
    (fun u => by rw [pow_zero, one_mul, hp])
  have hc (i : ℕ) : x k ∣ p.coeff i := by
    by_cases h : p.coeff i = 0
    · rw [h]; exact dvd_zero _
    obtain ⟨j, hj, hqj⟩ := orbit_expand_index hN he h
    rw [hqj]
    exact hx j ((Nat.mul_lt_mul_left hN).mp (by omega))
  have h1 := hp 1
  rw [Danielewski.scalar_one, one_pow, one_mul, one_pow, scale_one, AlgHom.id_apply] at h1
  rw [← h1, Polynomial.eval_eq_sum_range]
  exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (hc i) _

/-- An integral change of parameter forces the degree support to lie in
one residue class, even when the scaling degree is divisible by the
characteristic. -/
theorem front_support (hN : 0 < N) {i : ℕ} (hi : i ∣ N) (r s : ℕ)
    (hr : i ∣ r) (hs : i ∣ s)
    (hp : ∀ u : kˣ, Danielewski.scalar (A k) u ^ r * p.eval (Danielewski.scalar (A k) u) =
      Danielewski.scalar (A k) u ^ s * scale (u ^ N) a)
    {d : ℕ} (hd : p.coeff d ≠ 0) : i ∣ d := by
  obtain ⟨m, q, hq⟩ := weight_orbit a
  obtain ⟨j, hj, _⟩ := orbit_expand_index hN (orbit_expand_identity hq hp) hd
  apply (Nat.dvd_add_left (dvd_add (hi.mul_right m) hr)).mp
  rw [hj]
  exact dvd_add (hi.mul_right j) hs

theorem front_step (hN : 0 < N) {i : ℕ} (hi : i ∣ N) (r s : ℕ)
    (hr : i ∣ r) (hs : i ∣ s)
    (hp : ∀ u : kˣ, Danielewski.scalar (A k) u ^ r * p.eval (Danielewski.scalar (A k) u) =
      Danielewski.scalar (A k) u ^ s * scale (u ^ N) a)
    (h0 : p.eval 0 = 0) : Polynomial.X ^ i ∣ p := by
  apply Polynomial.X_pow_dvd_iff.mpr
  intro d hd
  by_contra hn
  have hz := Nat.eq_zero_of_dvd_of_lt (front_support hN hi r s hr hs hp hn) hd
  rw [hz, Polynomial.coeff_zero_eq_eval_zero] at hn
  exact hn h0

end ZariskiCancellationCharZeroDimThree.Asanuma
