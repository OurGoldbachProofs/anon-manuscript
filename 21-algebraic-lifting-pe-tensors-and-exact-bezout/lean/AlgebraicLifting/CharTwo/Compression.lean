import AlgebraicLifting.CharTwo.PointCountProof

namespace AlgebraicLifting.CharTwo.Frequency

theorem compression {n m size : ℕ} (hs : n + m ≤ size) :
    2 ^ m * 3 ^ n ≤ 3 ^ size := by
  apply (Nat.mul_le_mul_right (3 ^ n) (Nat.pow_le_pow_left (by decide : 2 ≤ 3) m)).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem pointCount_pow (size : ℕ) (K : Type) [Field K] [Fintype K] [CharP K 2] :
    PointCount K size (3 ^ size) := by
  intro n m hn hs A d r _
  exact (A.stratum_sharp hn d r).trans (Nat.mul_le_mul_right _ (compression hs))

theorem Pencil.stratum_bound {K : Type} [Field K] [Fintype K] [CharP K 2]
    {n m size : ℕ} (A : Pencil K n m) (hn : 0 < n) (hs : n + m ≤ size) (d r : ℕ) :
    A.count d r ≤ (2 ^ size * (2 * size + 3) ^ size) * Fintype.card K ^ (2*d+r+1) := by
  refine (A.stratum_sharp hn d r).trans (Nat.mul_le_mul_right _ ((compression hs).trans ?_))
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by omega) _

theorem uniformPointCount_explicit (size : ℕ) :
    ∃ C ≤ 3 ^ size, ∀ (K : Type) [Field K] [Fintype K] [CharP K 2], PointCount K size C :=
  ⟨_, le_rfl, pointCount_pow size⟩

theorem uniformPointCount_compressed : UniformPointCount :=
  fun size => ⟨3 ^ size, pointCount_pow size⟩

theorem uniformPointCount_proved : UniformPointCount := uniformPointCount_compressed

end AlgebraicLifting.CharTwo.Frequency
