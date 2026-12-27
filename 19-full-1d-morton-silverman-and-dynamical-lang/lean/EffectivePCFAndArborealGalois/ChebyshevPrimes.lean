import Mathlib
import EffectivePCFAndArborealGalois.RamificationWalls

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectivePCFAndArborealGalois.ChebyshevPrimes

export EffectivePCFAndArborealGalois.RamificationWalls (chebyshev_zero)

theorem trace_exists {K : Type*} [Field K] [IsAlgClosed K] (ht : (2:K) ≠ 0) (x : K) :
    ∃ z : K, z ≠ 0 ∧ z + z⁻¹ = x := by
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq ((x/2)^2-1) (n := 2) (by decide)
  have hp : (x/2 + y)*(x/2-y) = 1 := by linear_combination -hy
  have hn : x/2 + y ≠ 0 := left_ne_zero_of_mul_eq_one hp
  refine ⟨_, hn, ?_⟩
  rw [inv_eq_of_mul_eq_one_right hp]
  field_simp
  ring

theorem trace_pair {K : Type*} [Field K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a+a⁻¹ = b+b⁻¹) : a = b ∨ a = b⁻¹ := by
  have he : (a-b)*(a-b⁻¹) = 0 := by
    field_simp at h ⊢
    linear_combination h
  simpa [sub_eq_zero] using (mul_eq_zero.mp he)

theorem exact_order {K : Type*} [Field K] (ht : (2:K) ≠ 0) {z : K} {n : ℕ}
    (h : z^(2^(n+1)) = -1) : orderOf z = 2^(n+2) := by
  have hh : z^(2^(n+2)) = 1 := by rw [pow_succ _ (n+1), pow_mul, h]; norm_num
  obtain ⟨j,hj,hj'⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hh)
  rw [hj']
  by_cases he : j = n+2
  · rw [he]
  have he' : orderOf z ∣ 2^(n+1) := hj' ▸ (pow_dvd_pow 2 (by omega : j ≤ n+1))
  have h1 := orderOf_dvd_iff_pow_eq_one.mp he'
  rw [h] at h1
  exact False.elim (ht (by linear_combination -h1))

theorem prime_classes {p : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p) (x : ℤ) (n : ℕ)
    (h : (p:ℤ) ∣ (fun t : ℤ => t^2-2)^[n] x) :
    2^(n+2) ∣ p-1 ∨ 2^(n+2) ∣ p+1 := by
  let K := AlgebraicClosure (ZMod p)
  have ht : (2:K) ≠ 0 := by
    have hh := mt (CharP.cast_eq_zero_iff K p 2).mp
      (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hp2)
    simpa using hh
  obtain ⟨z,hz,he⟩ := trace_exists ht (x:K)
  have hi (j : ℕ) : (fun y : K => y^2-2)^[j] (x:K) =
      (((fun y : ℤ => y^2-2)^[j] x : ℤ) : K) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      push_cast
      rfl
  have hor : orderOf z = 2^(n+2) := by
    apply exact_order ht
    apply (chebyshev_zero z hz n).mp
    rw [he, hi]
    obtain ⟨u,hu⟩ := h
    rw [hu, Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero K p, zero_mul]
  have hf : z^p + (z^p)⁻¹ = z+z⁻¹ := by
    have e := congrArg (frobenius K p) he
    rw [map_add, map_inv₀, map_intCast, frobenius_def] at e
    exact e.trans he.symm
  rw [← hor, orderOf_dvd_iff_pow_eq_one, orderOf_dvd_iff_pow_eq_one]
  rcases trace_pair (pow_ne_zero p hz) hz hf with h1 | h2
  · left
    apply mul_right_cancel₀ hz
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p), h1, one_mul]
  · right
    rw [pow_succ, h2, inv_mul_cancel₀ hz]

end EffectivePCFAndArborealGalois.ChebyshevPrimes

#print axioms EffectivePCFAndArborealGalois.ChebyshevPrimes.trace_exists
#print axioms EffectivePCFAndArborealGalois.ChebyshevPrimes.trace_pair
#print axioms EffectivePCFAndArborealGalois.ChebyshevPrimes.exact_order
#print axioms EffectivePCFAndArborealGalois.ChebyshevPrimes.prime_classes
