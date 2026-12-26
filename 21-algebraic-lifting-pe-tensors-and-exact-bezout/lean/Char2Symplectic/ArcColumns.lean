import Char2Symplectic.Lift

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Char2Symplectic.Spectrum
open Polynomial Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem numeratorMultiple (T : End K V) (N : V →ₗ[K] K[X]) (d : K[X])
    (step : ∀ x, d ∣ N (T x) - X * N x)
    (v : V) (Q : K[X]) :
    d ∣ N ((aeval T Q) v) - Q * N v := by
  conv_rhs =>
    arg 2
    arg 1
    rw [Q.as_sum_range_C_mul_X_pow]
  rw [aeval_eq_sum_range,LinearMap.sum_apply,map_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  rw [LinearMap.smul_apply,map_smul,smul_eq_C_mul,mul_assoc,← mul_sub]
  exact dvd_mul_of_dvd_right (orbitDivisibility T N d v step i) _

/-- Fix any observer outside a chosen arc. The polynomial denominator
of that arc transports the column of its head to that of its tail. -/
theorem arcColumn [FiniteDimensional K V] (T : End K V) (N : V →ₗ[K] K[X])
    (d : K[X]) (v a b : V)
    (step : ∀ x, d ∣ N (T x) - X * N x)
    (cop : IsCoprime d (N v)) (dim : d.natDegree = finrank K V)
    (low : ∀ x, (N x).natDegree < d.natDegree)
    (Q : K[X]) (c : K) (fraction : Q * N b = C c * N a) :
    (aeval T Q) b = c • a := by
  have e := numeratorMultiple T N d step b Q
  rw [fraction,← smul_eq_C_mul,← map_smul] at e
  apply coprimeObservation T N d v step cop dim
  exact sub_eq_zero.mp (eq_zero_of_dvd_of_natDegree_lt e
    ((natDegree_sub_le ..).trans_lt (max_lt (low _) (low _))))

/-- The two-arc relation supplies an actual denominator in the
observer variable. -/
theorem observerFactor (u v f g : K[X]) (h : u * f = v * g)
    (ng : g ≠ 0) (common : IsCoprime f g) :
    ∃ Q : K[X], u = g * Q ∧ v = f * Q := by
  have dv : g ∣ u := common.symm.dvd_of_dvd_mul_right (h.symm ▸ dvd_mul_left g v)
  obtain ⟨Q,rfl⟩ := dv
  refine ⟨Q,rfl,?_⟩
  apply mul_right_cancel₀ ng
  rw [← h]
  ring

/-- At infinity the head column starts with a nonzero linear term.
A constant nonzero denominator cannot postpone it to order two. -/
theorem positiveCost (Q : K[X]) (nq : Q ≠ 0) (A : End K V)
    (w : V) (nz : w ≠ 0) (leading : (aeval A Q) w = 0) :
    0 < Q.natDegree := by
  by_contra! h
  have eq := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)
  have c : Q.coeff 0 ≠ 0 := fun z => nq (eq.trans (by rw [z,map_zero]))
  rw [eq,aeval_C,Algebra.algebraMap_eq_smul_one,LinearMap.smul_apply,one_apply_eq_self] at leading
  exact (smul_ne_zero c nz) leading

/-- In the linear case, compare the second coefficient twice, once
with an intervening inverse block set to zero. -/
theorem linearCost (D : End K V) (u v : V)
    (outside : D u = 0) (inside : D u + v = 0) (ne : v ≠ 0) : False := by
  exact ne (by simpa [outside] using inside)

theorem countInterior {I : Type*} (s : Finset I) (z : I → ℕ)
    (unit : ∀ i ∈ s, 1 ≤ z i)
    (rare : ∀ i ∈ s, ∀ j ∈ s, z i = 1 → z j = 1 → i = j) :
    2*s.card ≤ (∑ i ∈ s, z i) + 1 := by
  classical
  have bound (t : Finset I) (lo : ∀ i ∈ t, 2 ≤ z i) :
      2 * t.card ≤ ∑ i ∈ t, z i := by
    simpa [mul_comm] using (Finset.sum_le_sum (f := fun _ => 2) lo)
  by_cases h : ∀ i ∈ s, 2 ≤ z i
  · exact (bound s h).trans (Nat.le_succ _)
  push Not at h
  obtain ⟨i,hi,e⟩ := h
  have one : z i = 1 := by have := unit i hi; omega
  have b := bound (s.erase i) (by
    intro j hj
    obtain ⟨ne,hj⟩ := Finset.mem_erase.mp hj
    have n : z j ≠ 1 := fun p => ne (rare j hj i hi p one)
    have := unit j hj
    omega)
  have c := Finset.card_erase_add_one hi
  have d := Finset.sum_erase_add _ z hi
  omega

theorem quarticLength {I : Type*} (s : Finset I) (z : I → ℕ) (x y k : ℕ)
    (size : s.card + 2 = k)
    (budget : x+y+(∑ i ∈ s, z i) = 16)
    (unit : ∀ i ∈ s, 1 ≤ z i)
    (rare : ∀ i ∈ s, ∀ j ∈ s, z i = 1 → z j = 1 → i = j)
    (left : 4 ≤ x) (right : 4 ≤ y) :
    k ≤ 6 ∧ (k = 6 → x+y ≤ 9) := by
  have := countInterior s z unit rare
  omega

end Char2Symplectic.Spectrum
