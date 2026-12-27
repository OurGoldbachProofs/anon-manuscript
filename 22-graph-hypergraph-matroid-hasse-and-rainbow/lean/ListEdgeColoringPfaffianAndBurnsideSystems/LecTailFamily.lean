import ListEdgeColoringPfaffianAndBurnsideSystems.LecTailMatrix
import ListEdgeColoringPfaffianAndBurnsideSystems.LecTailMoment

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec

namespace Tail

variable {m d : ℕ} (J : Anti.I m ≃ Option (Fin d))

theorem mass_iff (r : ℕ) :
    mass J r ≠ 0 ↔ (Sign.pfaffian J ℚ (Wide.flags J r) ^ (d+r)).coeff
      (Sign.squarefree (Complete.Edge d ⊕ Wide.Y m r)) ≠ 0 := by
  have h := identity J r
  have hc := pow_ne_zero (d+r) (scale_ne m)
  have hf := pow_ne_zero m (Nat.cast_ne_zero (R := ℚ) |>.mpr (Nat.factorial_ne_zero r))
  constructor
  · intro hn hz
    exact (mul_ne_zero hn hf) (h.symm.trans (by rw [hz,mul_zero]))
  intro hn hz
  exact (mul_ne_zero hc hn) (h.trans (by rw [hz,zero_mul]))

theorem seeds (N : ℕ) : ∃ r > N, mass J r ≠ 0 := by
  obtain ⟨p,hle,hp⟩ := Nat.exists_infinite_primes (d+N+3)
  let r := p-(d+2)
  have hj := Wide.order_of_pairs J
  have : Fact p.Prime := ⟨hp⟩
  have hu := Wide.parallel_unit (r := r) (p := p) J hj (by unfold r; omega)
    (hp.odd_of_ne_two (by omega))
  rw [Sign.pfaffian_count] at hu
  refine ⟨r,by unfold r; omega,(mass_iff J r).mpr ?_⟩
  rw [Sign.pfaffian_count]
  refine mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    (Int.cast_ne_zero.mpr fun hz => hu ?_)
  rw [hz,Int.cast_zero,mul_zero]

theorem eventually_nonzero : ∃ N : ℕ, ∀ r > N, mass J r ≠ 0 :=
  cofinite (series J) _ (scale_ne m) (constant_series J) d (seeds J)

/-- Every sufficiently large multiplicity works, including both parities.
There is no prime condition on the number of vertices or on the new degree. -/
theorem eventually_sharp : ∃ N : ℕ, ∀ r > N, ∀ k, Sign.Sharp (Wide.flags J r) k := by
  obtain ⟨N,h⟩ := eventually_nonzero J
  refine ⟨N,fun r hr k => Sign.sharp_unit _ J ℚ (by omega)
    (Wide.port_injective J r none) ((mass_iff J r).mp (h r hr)) k⟩

end Tail

end Lec
