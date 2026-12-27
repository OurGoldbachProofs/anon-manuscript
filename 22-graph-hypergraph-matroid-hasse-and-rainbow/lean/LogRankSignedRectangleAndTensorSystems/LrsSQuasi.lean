import LogRankSignedRectangleAndTensorSystems.LrsSHls

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

-- A fixed power absorbs multiplicative and additive constants, including
-- all bounded ranks. The exponent itself is uniform across dimensions.
def polyLogBits (k r : ℕ) : ℕ := (Nat.clog 2 r + 2) ^ k

theorem polyLogBits_mono (k : ℕ) : Monotone (polyLogBits k) := by
  intro x y h
  exact Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.clog_mono_right _ h) _) _

theorem polyLogBits_scale {r s : ℕ} (h : s ≤ 8 * (r + 1) ^ 2) (k : ℕ) :
    polyLogBits k s ≤ polyLogBits (3 * k) r := by
  let l := Nat.clog 2 r
  have hr : r + 1 ≤ 2 ^ (l + 1) := by
    rw [pow_succ]
    have h1 : r ≤ 2 ^ l := Nat.le_pow_clog (by decide) r
    have h2 : 0 < 2 ^ l := by positivity
    omega
  have hs : Nat.clog 2 s ≤ 3 + (l + 1) * 2 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add, pow_mul]
    exact h.trans (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hr 2))
  unfold polyLogBits
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  change Nat.clog 2 s + 2 ≤ (l + 2) ^ 3
  nlinarith only [hs, Nat.zero_le (l ^ 3), Nat.zero_le (l ^ 2)]

def RankToPartition : Prop :=
  ∃ k : ℕ, ∀ {X Y : Type} [Fintype X] [Fintype Y] (M : Matrix X Y ℝ),
    Binary M → nrr M ≤ 2 ^ polyLogBits k M.rank

def SignedToPartition : Prop :=
  ∃ k : ℕ, ∀ {X Y : Type} [Fintype X] [Fintype Y] (M : Matrix X Y ℝ),
    Binary M → nrr M ≤ 2 ^ polyLogBits k (srr M)

theorem hls_partition_equivalence : RankToPartition ↔ SignedToPartition := by
  constructor
  · rintro ⟨k,h⟩
    refine ⟨k,fun M hb => (h M hb).trans ?_⟩
    exact Nat.pow_le_pow_right (by decide) (polyLogBits_mono _ (rank_le_srr hb))
  · rintro ⟨k,h⟩
    refine ⟨3*k,fun M hb => (h M hb).trans ?_⟩
    apply Nat.pow_le_pow_right (by decide)
    apply polyLogBits_scale
    exact (hls_signed_bound hb).trans ((hlsCost_poly _).trans
      (Nat.mul_le_mul_right _ (by decide : 4 ≤ 8)))

def Large {X Y : Type} [Fintype X] [Fintype Y] (M : Matrix X Y ℝ) (t : ℕ) : Prop :=
  ∃ a : Finset X, ∃ b : Finset Y,
    (Fintype.card X * Fintype.card Y ≤ 2^t * (a.card * b.card)) ∧
    ∃ v : ℝ, ∀ x ∈ a, ∀ y ∈ b, M x y = v

def RankToLarge : Prop :=
  ∃ k : ℕ, ∀ {X Y : Type} [Fintype X] [Fintype Y] (M : Matrix X Y ℝ),
    Binary M → Large M (polyLogBits k M.rank)

end LogRankSignedRectangleAndTensorSystems
