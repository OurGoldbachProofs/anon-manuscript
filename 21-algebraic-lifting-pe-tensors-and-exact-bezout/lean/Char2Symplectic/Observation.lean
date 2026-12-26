import Char2Symplectic.RootLoss

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Char2Symplectic.Spectrum
open Polynomial Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem orbitDivisibility (T : End K V) (N : V →ₗ[K] K[X]) (d : K[X]) (v : V)
    (step : ∀ u, d ∣ N (T u) - X*N u) (m : ℕ) :
    d ∣ N ((T^m) v) - X^m*N v := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp]
    have h := dvd_add (step ((T^m) v)) (dvd_mul_of_dvd_right ih X)
    convert h using 1
    ring

noncomputable def orbitMap (n : ℕ) (T : End K V) (v : V) : (Fin n → K) →ₗ[K] V where
  toFun c := ∑ i, c i • (T^i.val) v
  map_add' := by intros; simp [add_smul,Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.smul_sum,mul_smul]

theorem orbitKernel {n : ℕ} (T : End K V) (N : V →ₗ[K] K[X]) (d : K[X]) (v : V)
    (step : ∀ u, d ∣ N (T u) - X*N u) (cop : IsCoprime d (N v))
    (hd : d.natDegree = n) (c : Fin n → K) (lost : N (orbitMap n T v c) = 0) :
    c = 0 := by
  let P := ∑ i, C (c i) * X^i.val
  have eq : d ∣ N (orbitMap n T v c) - P*N v := by
    change d ∣ N (∑ i, c i • (T^i.val) v) - _ * _
    rw [map_sum,show P = ∑ i, C (c i) * X^i.val from rfl,Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro i _
    rw [map_smul,smul_eq_C_mul,mul_assoc,← mul_sub]
    exact dvd_mul_of_dvd_right (orbitDivisibility T N d v step i.val) _
  rw [lost,zero_sub,dvd_neg] at eq
  have dv := cop.dvd_of_dvd_mul_right eq
  funext j
  have small : P.natDegree ≤ n-1 := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C,natDegree_X_pow]
    omega
  have z : P = 0 := by
    by_contra bad
    have same := natDegree_le_of_dvd dv bad
    have hpos := j.isLt
    omega
  have h := congrArg (fun p : K[X] => p.coeff j.val) z
  simp [P,Fin.val_inj] at h
  exact h

/-- Invert the numerator coordinates even when the scalar
self-response polynomial is not constant. -/
theorem coprimeObservation [FiniteDimensional K V] (T : End K V)
    (N : V →ₗ[K] K[X]) (d : K[X]) (v : V)
    (step : ∀ u, d ∣ N (T u) - X*N u) (cop : IsCoprime d (N v))
    (hd : d.natDegree = finrank K V) : Function.Injective N := by
  let n := finrank K V
  let f := orbitMap n T v
  have kill : ∀ c, N (f c) = 0 → c = 0 := orbitKernel T N d v step cop hd
  have hi : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro c hz
    apply kill
    rw [hz,map_zero]
  have hs : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [n])).mp hi
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x
  obtain ⟨c,rfl⟩ := hs x
  intro h
  rw [kill c h,map_zero]

end Char2Symplectic.Spectrum
