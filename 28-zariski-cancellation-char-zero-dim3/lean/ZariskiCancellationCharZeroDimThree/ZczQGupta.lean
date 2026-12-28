import ZariskiCancellationCharZeroDimThree.ZczQStep
import ZariskiCancellationCharZeroDimThree.ZczEObstruction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Asanuma

noncomputable section

/-- The invariant axis in the inseparable example. The proof uses a
one-parameter limit with integral weights, then descends from an infinite field. -/
theorem gupta_rigid_infinite (k : Type) [Field k] [CharP k 2] [Infinite k]
    (φ : A k →ₐ[k] Polynomial (A k)) (hφ : IsExpMap φ) :
    φ (x k) = Polynomial.C (x k) := by
  let : IsDomain (A k) := domain k
  apply involution_principal (exp_involution hφ) (exp_eval_zero hφ)
  apply divides_poly
  intro i
  obtain ⟨N,hN,hg⟩ := regular_zero hφ
  obtain ⟨p,hp,_⟩ := fixed_limit hφ hN hg (x k) i
  apply front_x (p := p) hN
  intro u
  rw [hp, curve_formula φ (track_x k N), zero_mul, add_zero, pow_zero, one_mul]

theorem gupta_rigid (k : Type) [Field k] [CharP k 2]
    (φ : A k →ₐ[k] Polynomial (A k)) (hp : IsExpMap φ) :
    φ (x k) = Polynomial.C (x k) := transfer_fixed gupta_rigid_infinite k φ hp

theorem gupta_ML (k : Type) [Field k] [CharP k 2] : x k ∈ ML_exp k (A k) :=
  (mem_ML_exp _).mpr (gupta_rigid k)

theorem gupta_nonpolynomial (k : Type) [Field k] [CharP k 2] :
    IsEmpty (A k ≃ₐ[k] MvPolynomial (Fin 3) k) :=
  ML_exp_witness (Fin 3) (x_nonscalar k) (gupta_rigid k)

/-- The threefold is a counterexample over every field of characteristic two. -/
theorem gupta_counterexample (k : Type) [Field k] [CharP k 2] :
    Nonempty (Polynomial (A k) ≃ₐ[k] MvPolynomial (Fin 4) k) ∧
      ¬ Nonempty (A k ≃ₐ[k] MvPolynomial (Fin 3) k) :=
  ⟨⟨guptaCylinder k 2⟩, fun ⟨e⟩ => (gupta_nonpolynomial k).false e⟩

end

end ZariskiCancellationCharZeroDimThree.Asanuma
