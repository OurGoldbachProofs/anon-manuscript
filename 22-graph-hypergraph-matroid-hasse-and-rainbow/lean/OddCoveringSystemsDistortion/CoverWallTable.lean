import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OddCoveringSystemsDistortion

/-- Universal lower table, in millionths, for the independent comparison of
the full divisor family through exponent five. -/
def smallOddPrimes : List ℕ :=
  [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]

def wallAt (v : List ℕ) (h : ℕ) : ℕ := v[min h 64]?.getD 0

def wallMin (d s a l v : ℕ) : ℕ :=
  let left := (a * 1000000 + (d-s) * l + v) / d
  let right := ((2*a-d) * 1000000 + (d-2*s) * l + 2*v) / d
  let edge := min left right
  if 2*a < d then min edge (((d-a-s)*l + v) / (d-a)) else edge

def fiveLoad (p h : ℕ) : ℕ := h * (1 + p + p^2 + p^3 + p^4)

def fiveTail (p : ℕ) (g : ℕ → ℕ) (h : ℕ) : ℕ :=
  (p-1) * (p^3 * g (2*h) + p^2 * g (3*h) + p * g (4*h) + g (5*h)) + g (6*h)

def wallCell (p : ℕ) (v : List ℕ) (h : ℕ) : ℕ :=
  wallMin (p^5) (p^4) (fiveLoad p h) (wallAt v h) (fiveTail p (wallAt v) h)

def wallTable : List ℕ → List ℕ
  | [] => []
  | p :: ps => (List.range 65).map (wallCell p (wallTable ps))

theorem wallAt_step (p h : ℕ) (ps : List ℕ) :
    wallAt (wallTable (p :: ps)) h = wallCell p (wallTable ps) (min h 64) := by
  have he : min h 64 < 65 := by omega
  simp [wallAt, wallTable, he]

theorem wall_primes : ∀ p ∈ smallOddPrimes, 3 ≤ p ∧ p.Prime ∧ Odd p := by
  have h : ∀ p ∈ smallOddPrimes, 3 ≤ p ∧ p.Prime ∧ p % 2 = 1 := by decide +kernel
  exact fun p hp => ⟨(h p hp).1,(h p hp).2.1,Nat.odd_iff.mpr (h p hp).2.2⟩

set_option maxHeartbeats 4000000 in
theorem wall_number : wallAt (wallTable smallOddPrimes) 1 = 1053999 := by
  decide +kernel

end OddCoveringSystemsDistortion

#print axioms OddCoveringSystemsDistortion.wallAt_step
#print axioms OddCoveringSystemsDistortion.wall_primes
#print axioms OddCoveringSystemsDistortion.wall_number
