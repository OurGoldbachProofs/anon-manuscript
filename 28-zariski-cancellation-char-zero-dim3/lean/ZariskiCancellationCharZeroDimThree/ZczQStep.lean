import ZariskiCancellationCharZeroDimThree.ZczQLimit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Asanuma

noncomputable section

variable {k : Type} [Field k]
variable {φ : A k →ₐ[k] Polynomial (A k)} {N e r s : ℕ} {a : A k}

variable [CharP k 2] [Infinite k]

theorem regular_step (hφ : IsExpMap φ) (hN : 0 < N) (hg : Good φ N (e+1))
    (ha : Track N r s a) (hr : N ∣ r) (hs : N ∣ s)
    (hdeg : ∀ i : ℕ, 0 < i → i ≤ (φ a).natDegree → i ∣ N) :
    Danielewski.Extends fun u => curve φ N e u a := by
  apply glue_coeffs _ (φ a).natDegree (curve_bound φ ha e)
  intro i hi
  by_cases hi0 : i = 0
  · subst i
    refine ⟨Polynomial.C a, fun u => ?_⟩
    change _ = (curve φ N e u a).coeff 0
    rw [Polynomial.eval_C, Polynomial.coeff_zero_eq_eval_zero, curve, scaled_zero hφ]
  have hiN := hdeg i (Nat.pos_of_ne_zero hi0) hi
  obtain ⟨p,hp,hp0⟩ := fixed_limit hφ hN hg a i
  have hd : Polynomial.X^i ∣ p := by
    apply front_step (a := (φ a).coeff i) hN hiN r (s+(e+1)*i)
      (hiN.trans hr) (dvd_add (hiN.trans hs) (dvd_mul_left _ _))
    · intro u
      rw [hp, curve_formula φ ha]
    · rw [hp0, Polynomial.coeff_C, ite_eq_right hi0]
  obtain ⟨q,rfl⟩ := hd
  refine ⟨q,fun u => ?_⟩
  have he := hp u
  rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, curve_succ φ ha] at he
  exact ((Danielewski.scalar_unit (A k) u).pow i).mul_right_inj.mp he

theorem regular_zero (hφ : IsExpMap φ) :
    ∃ N, 0 < N ∧ Good φ N 0 := by
  let d := (φ (x k)).natDegree + (φ (y k)).natDegree +
    (φ (z k)).natDegree + (φ (t k)).natDegree
  let m := d.factorial
  have hm : 0 < m := Nat.factorial_pos d
  refine ⟨m,hm,?_⟩
  obtain ⟨e,he⟩ := good_exists hφ m
  induction e with
  | zero => exact he
  | succ e ih =>
    apply ih
    apply good_generators
    · apply regular_step hφ hm he (track_x k m) dvd_rfl (dvd_zero _)
      exact fun i hi hv => Nat.dvd_factorial hi (by unfold d; omega)
    · apply regular_step hφ hm he (track_y k m) (dvd_zero _) (dvd_mul_left _ _)
      exact fun i hi hv => Nat.dvd_factorial hi (by unfold d; omega)
    · apply regular_step hφ hm he (track_z k m) (dvd_zero _) (dvd_zero _)
      exact fun i hi hv => Nat.dvd_factorial hi (by unfold d; omega)
    · apply regular_step hφ hm he (track_t k m) (dvd_zero _) (dvd_zero _)
      exact fun i hi hv => Nat.dvd_factorial hi (by unfold d; omega)

end

end ZariskiCancellationCharZeroDimThree.Asanuma
