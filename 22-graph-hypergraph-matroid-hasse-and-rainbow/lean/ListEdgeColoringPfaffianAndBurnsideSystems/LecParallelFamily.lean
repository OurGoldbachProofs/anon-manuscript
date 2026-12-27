import ListEdgeColoringPfaffianAndBurnsideSystems.LecParallelMoment
import ListEdgeColoringPfaffianAndBurnsideSystems.LecThreshold
import Mathlib.Data.Nat.Prime.Infinite

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec

namespace Wide

variable {m d : ℕ} (J : Anti.I m ≃ Option (Fin d))

include J in
theorem order_of_pairs : d + 1 = 2 * m := by
  have h := Fintype.card_congr J
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_option, Fintype.card_fin] at h
  omega

/-- On 2m vertices put a single copy of every edge, then add r more
copies of the matching determined by J. Every edge has its own list.
The three indices equal d+r whenever d+r+2 is prime. -/
theorem parallel_family (r : ℕ) (hp : Nat.Prime (d+r+2)) (k : ℕ) :
    Sign.Sharp (flags J r) k := by
  have : Fact (d+r+2).Prime := ⟨hp⟩
  have h := order_of_pairs J
  have hd : 0 < d := by omega
  have ho : Odd (d+r+2) := hp.odd_of_ne_two (by omega)
  exact Sign.sharp_unit _ J (ZMod (d+r+2)) (by omega) (port_injective J r none)
    (parallel_unit J h (by omega) ho) k

/-- No primality restriction on half the number of vertices. -/
theorem arbitrarily_many (N : ℕ) :
    ∃ r > N, ∀ k, Sign.Sharp (flags J r) k := by
  obtain ⟨p,hle,hp⟩ := Nat.exists_infinite_primes (d+N+3)
  let r := p-(d+2)
  have he : d+r+2 = p := by unfold r; omega
  exact ⟨r, by unfold r; omega, parallel_family J r (by rwa [he])⟩

end Wide

end Lec
