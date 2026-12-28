import ZariskiCancellationCharZeroDimThree.ZczDConjugation
import ZariskiCancellationCharZeroDimThree.ZczDDegeneration

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree.Danielewski

variable {k : Type} [Field k]

theorem deform_iterate (D : Derivation k (A₂ k) (A₂ k)) (e : ℕ)
    (t : kˣ) (n : ℕ) (a : A₂ k) :
    (deform D e t)^[n] (dilation t a) =
      scalar (A₂ k) t ^ (n*e) * dilation t ((D^[n]) a) := by
  induction n with
  | zero => rw [zero_mul, pow_zero, one_mul]; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Derivation.leibniz]
    have hz : deform D e t (scalar (A₂ k) t ^ (n*e)) = 0 := by
      rw [scalar, ← map_pow, Derivation.map_algebraMap]
    rw [hz, smul_zero, add_zero, smul_eq_mul, deform_apply, ← dilation_symm,
      AlgEquiv.symm_apply_apply, Function.iterate_succ_apply', Nat.succ_mul, pow_add,
      mul_assoc, dilation_apply]

theorem uniform_eigen {D : Derivation k (A₂ k) (A₂ k)} (hD : IsLND D) (e : ℕ)
    {a : A₂ k} (h : ∀ t : kˣ, ∃ b : A₂ k, IsUnit b ∧ deform D e t b = 0 ∧
      dilation t a = b * a) : UniformOn (deform D e) a := by
  obtain ⟨n, hn⟩ := hD a
  refine ⟨n, fun t => ?_⟩
  obtain ⟨b, hu, hb, he⟩ := h t
  have hi := deform_iterate D e t n a
  rw [he, lnd_iterate_mul_const _ hb, hn, map_zero, mul_zero] at hi
  exact hu.mul_left_cancel (hi.trans (mul_zero b).symm)

theorem uniform_deform {D : Derivation k (A₂ k) (A₂ k)} (hD : IsLND D) (e : ℕ)
    (a : A₂ k) : UniformOn (deform D e) a := by
  induction a using second_induction with
  | hC c => exact ⟨1, fun t => (deform D e t).map_algebraMap c⟩
  | hadd _ _ ha hb => exact uniform_add ha hb
  | hx a ha =>
    apply uniform_mul ha
    exact uniform_eigen hD e fun t =>
      ⟨_, scalar_unit _ t, (deform D e t).map_algebraMap _, dilate_x t⟩
  | hy a ha =>
    apply uniform_mul ha
    refine uniform_eigen hD e fun t =>
      ⟨_, (scalar_unit _ t⁻¹).pow 2, ?_, dilate_y t⟩
    rw [scalar, ← map_pow, Derivation.map_algebraMap]
  | hz a ha =>
    apply uniform_mul ha
    refine uniform_eigen hD e fun t => ⟨1, isUnit_one, (deform D e t).map_one_eq_zero, ?_⟩
    rw [one_mul, dilation_apply, dilate_z]

end ZariskiCancellationCharZeroDimThree.Danielewski
