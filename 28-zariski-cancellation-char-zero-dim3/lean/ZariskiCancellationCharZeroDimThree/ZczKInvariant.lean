import ZariskiCancellationCharZeroDimThree.ZczKTransverse
import ZariskiCancellationCharZeroDimThree.ZczKVelocity
import ZariskiCancellationCharZeroDimThree.ZczKEuler

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Cubic

noncomputable section

variable {k R : Type} [Field k] [CommRing R] [Algebra k R]

theorem log_power (D : Vec k R) (x f : R) (n : ℕ) (hf : D f = 0) :
    x*D (x^n*f) = (n:R)*(x^n*f)*D x := by
  cases n with
  | zero => simp [hf]
  | succ n =>
    rw [Derivation.leibniz, Derivation.leibniz_pow, hf, smul_zero, zero_add,
      smul_eq_mul, nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel, pow_succ]
    ring

variable [CharZero k]

theorem euler_identity {f : A k} {p : P k} {n : ℕ}
    (hf : f ∈ ML k (A k)) (hp : ev k p = x k^n*f) :
    MvPolynomial.X 0 * MvPolynomial.pderiv 0 p = (n : P k)*p := by
  let : Infinite k := Infinite.of_injective (fun n : ℕ => (n : k)) Nat.cast_injective
  obtain ⟨D,hd,hx,_⟩ := moving k
  have h := log_power D (x k) f n (mem_ML.mp hf D hd)
  have ht := transverse hf hp
  rw [← hp, chain_ev, ht 1 (by decide), ht 2 (by decide), ht 3 (by decide),
    map_zero, zero_mul, zero_mul, zero_mul, add_zero, add_zero, add_zero, hx, ← mul_assoc] at h
  apply mul_right_cancel₀ (velocity_ne k)
  apply ev_inj
  rw [map_mul, map_mul, map_mul, map_mul, evX, map_natCast]
  exact h

theorem cylinder_ML : ML k (Polynomial (Three k)) = ⊥ := by
  apply bot_unique
  intro f hf
  obtain ⟨n,p,hp⟩ := numerator k f
  have h := homogeneous_axis p 0 n (transverse hf hp) (euler_identity hf hp)
  apply Algebra.mem_bot.mpr
  refine ⟨p.coeff (Finsupp.single 0 n), ?_⟩
  apply cancelX n
  rw [← hp]
  conv => rhs; rw [h, map_mul, map_pow, evX, MvPolynomial.C_eq_algebraMap, AlgHom.commutes]
  exact mul_comm (x k^n) (algebraMap k (A k) (p.coeff (Finsupp.single 0 n)))

end

end ZariskiCancellationCharZeroDimThree.Cubic
