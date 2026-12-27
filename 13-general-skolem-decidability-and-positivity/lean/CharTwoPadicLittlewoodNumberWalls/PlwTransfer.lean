module

public import CharTwoPadicLittlewoodNumberWalls.PlwTransferBasis
public import CharTwoPadicLittlewoodNumberWalls.PlwCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

noncomputable section

namespace Plw

variable {K : Type*} [Field K]

/-- Uniform bound for the negative of the Littlewood exponent, allowing
all shifts P^s and leaving Q unrestricted. -/
def PBounded (P : Polynomial K) (L : Polynomial K →ₗ[K] K) (C : ℕ) : Prop :=
  ∀ (s : ℕ) (Q : Polynomial K), Q ≠ 0 →
    ∃ n < Q.natDegree + C, L (P ^ s * Q * Polynomial.X ^ n) ≠ 0

variable (P : Polynomial K) (hP : 0 < P.natDegree) (S : ℕ → K)

theorem highest_block {d : ℕ} {Q : Polynomial K} (hQ : Q ≠ 0)
    (a : Fin P.natDegree → Fin (d+1) → K)
    (ha : Q = ∑ j, ∑ k, a j k • (Polynomial.X ^ j.val * P ^ k.val)) :
    ∃ j, a j ≠ 0 ∧ ∀ b, a b ≠ 0 → b.val ≤ j.val := by
  classical
  let T := Finset.univ.filter fun j => a j ≠ 0
  have ht : T.Nonempty := by
    by_contra h
    have hz : ∀ j, a j = 0 := by
      intro j
      by_contra hj
      exact h ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    exact hQ (by simp [ha, hz])
  obtain ⟨j, hj, hm⟩ := Finset.exists_max_image T Fin.val ht
  exact ⟨j, (Finset.mem_filter.mp hj).2, fun b hb =>
    hm b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)⟩

/-- Testing the highest occupied row against X^(e−1−j) kills all lower rows
without taking any product outside the block. -/
theorem test_highest_block {d : ℕ} (s i : ℕ)
    (a : Fin P.natDegree → Fin (d+1) → K) (j : Fin P.natDegree)
    (hm : ∀ b, a b ≠ 0 → b.val ≤ j.val) {r : ℕ} (hr : j.val + r + 1 = P.natDegree) :
    substituted P hP S (P ^ s * (∑ b, ∑ k, a b k • (Polynomial.X ^ b.val * P ^ k.val))
      * (Polynomial.X ^ r * P ^ i)) =
      (∑ k, S (s+i+k.val) * a j k) / P.leadingCoeff := by
  simp only [Finset.mul_sum, Finset.sum_mul, map_sum, mul_smul_comm, smul_mul_assoc,
    map_smul, smul_eq_mul]
  have ident (b : Fin P.natDegree) (k : Fin (d+1)) :
      P ^ s * (Polynomial.X ^ b.val * P ^ k.val) * (Polynomial.X ^ r * P ^ i) =
        Polynomial.X ^ (b.val + r) * P ^ (s+i+k.val) := by
    simp only [pow_add]
    ring
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ident, substituted_block P hP S (by omega), ite_eq_left hr, div_eq_mul_inv]
    ring
  intro b _ hb
  by_cases hz : a b = 0
  · simp [hz]
  have hl : b.val < j.val := lt_of_le_of_ne (hm b hz) (fun he => hb (Fin.ext he))
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [ident, substituted_block P hP S (by omega), ite_eq_right (by omega), mul_zero]

/-- Robertson's lower bound for arbitrary nonconstant P over the same field. -/
theorem transfer_bound {B : ℕ} (h : Bounded S B) :
    PBounded P (substituted P hP S) (B * P.natDegree) := by
  intro s Q hQ
  let d := Q.natDegree / P.natDegree
  have hd : Q.natDegree < (d+1) * P.natDegree := by
    rw [Nat.succ_mul]
    exact Nat.lt_div_mul_add hP
  obtain ⟨a, ha⟩ := blocks_exist P hP Q hd
  obtain ⟨j, hj, hm⟩ := highest_block P hQ a ha
  obtain ⟨i, hi, hv⟩ := h s d (a j) hj
  let r := P.natDegree - 1 - j.val
  have hr : j.val + r + 1 = P.natDegree := by unfold r; omega
  let R : Polynomial K := Polynomial.X ^ r * P ^ i
  have hR : R.natDegree < Q.natDegree + B * P.natDegree := by
    calc
      R.natDegree ≤ r + i * P.natDegree := by
        simpa only [Polynomial.natDegree_X, Polynomial.natDegree_pow, mul_one] using
          (Polynomial.natDegree_mul_le (p := (Polynomial.X : Polynomial K) ^ r) (q := P ^ i))
      _ < (i + 1) * P.natDegree := by rw [Nat.succ_mul]; omega
      _ ≤ (d + B) * P.natDegree := Nat.mul_le_mul_right _ hi
      _ ≤ Q.natDegree + B * P.natDegree := by
        rw [Nat.add_mul]
        exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  refine monomials_detect _ _ R hR ?_
  unfold R
  rw [ha, test_highest_block P hP S s i a j hm hr]
  exact div_ne_zero hv (Polynomial.leadingCoeff_ne_zero.mpr (positiveDegree_ne_zero hP))

/-- Evaluating a multiplier q(P) against an arbitrary basis element. -/
theorem test_packet {d : ℕ} (s i : ℕ) (q : Fin (d+1) → K) {j : ℕ}
    (hj : j < P.natDegree) :
    substituted P hP S (P ^ s * (∑ k, q k • P ^ k.val) * (Polynomial.X ^ j * P ^ i)) =
      if j+1 = P.natDegree then (∑ k, S (s+i+k.val) * q k) / P.leadingCoeff else 0 := by
  simp only [Finset.mul_sum, Finset.sum_mul, map_sum, mul_smul_comm, smul_mul_assoc,
    map_smul, smul_eq_mul]
  have ident (k : Fin (d+1)) :
      P ^ s * P ^ k.val * (Polynomial.X ^ j * P ^ i) = Polynomial.X ^ j * P ^ (s+i+k.val) := by
    simp only [pow_add]
    ring
  split
  next hj' =>
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ident, substituted_block P hP S hj, ite_eq_left hj', div_eq_mul_inv]
    ring
  next hj' =>
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [ident, substituted_block P hP S hj, ite_eq_right hj', mul_zero]

/-- Restricting to q(P) proves sharpness, even between consecutive multiples of e. -/
theorem reflect_bound {C : ℕ} (h : PBounded P (substituted P hP S) C) :
    Bounded S (C / P.natDegree) := by
  intro s d q hq
  let Q := ∑ k, q k • P ^ k.val
  have hdeg : Q.natDegree ≤ d * P.natDegree := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
    refine le_trans (Polynomial.natDegree_smul_le _ _) ?_
    rw [Polynomial.natDegree_pow]
    exact Nat.mul_le_mul_right _ (Nat.le_of_lt_succ k.isLt)
  obtain ⟨n, hn, hz⟩ := h s Q (polynomial_packet_ne_zero P hP q hq)
  obtain ⟨m, hm, hne⟩ := blocks_detect P hP _ _ hn hz
  unfold Q at hne
  rw [test_packet P hP S s _ q (Nat.mod_lt _ hP)] at hne
  split at hne
  next he =>
    refine ⟨m / P.natDegree, ?_, fun hzero => hne (by rw [hzero, zero_div])⟩
    have ht : m / P.natDegree + 1 ≤ (d * P.natDegree + C) / P.natDegree := by
      rw [Nat.le_div_iff_mul_le hP, Nat.succ_mul, Nat.mul_comm (m / P.natDegree)]
      have := Nat.div_add_mod m P.natDegree
      omega
    rwa [Nat.add_comm (d * P.natDegree), Nat.add_mul_div_right _ _ hP, Nat.add_comm _ d] at ht
  next => exact (hne rfl).elim

theorem transfer_exact (C : ℕ) :
    PBounded P (substituted P hP S) C ↔ Bounded S (C / P.natDegree) := by
  refine ⟨reflect_bound P hP S, fun h s Q hQ => ?_⟩
  obtain ⟨n, hn, hnz⟩ := transfer_bound P hP S h s Q hQ
  exact ⟨n, hn.trans_le (Nat.add_le_add_left (Nat.div_mul_le_self _ _) _), hnz⟩

end Plw

end
