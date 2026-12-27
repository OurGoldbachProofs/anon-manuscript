import HassePolynomialMethod.ConflictMoments

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace HassePolynomialMethod
open Polynomial Finset

open scoped Classical
variable {I E K : Type*} [Field K] [Fintype I] [DecidableEq I]
variable {p e q : ℕ} [Fact p.Prime] [CharP K p]

omit [DecidableEq I] in
theorem spin_ne (x : I → Bool) : spin K x ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i _
  unfold signBit
  split <;> simp

theorem layer_balance (hq : q = p ^ e) (d : I → ℕ) (hd : ∀ i, ∃ a, d i = p ^ a)
    (large : q ≤ ∑ i, d i) {b : ℕ} (hb : b < q) :
    ∑ x ∈ layer d q b, spin K x = 0 := by
  have he : freeMass d ∅ ∅ = ∑ i, d i := by simp [freeMass]
  have hm : q < freeMass d ∅ ∅ + 1 := by omega
  simpa [Fits,accepts,ne_of_gt hm] using pin_sum (K := K) hq d hd ∅ ∅ hm.le hb

/-- A constant binomial moment off one prescribed word determines the critical sum. -/
theorem defect_value (hq : q = p ^ e) (d : I → ℕ) (hd : ∀ i, ∃ a, d i = p ^ a)
    (large : q ≤ ∑ i, d i) (B : Finset E) (U V : E → Finset I) (k : ℕ)
    {b : ℕ} (hb : b < q) {z : I → Bool} (hz : z ∈ layer d q b) (c : K)
    (off : ∀ x ∈ layer d q b, x ≠ z → ((hitLabels B U V x).card.choose k : K) = c) :
    moment K B U V d q b k = spin K z * (((hitLabels B U V z).card.choose k : K) - c) := by
  have hs := layer_balance (K := K) hq d hd large hb
  have hdif : moment K B U V d q b k =
      ∑ x ∈ layer d q b, spin K x * (((hitLabels B U V x).card.choose k : K) - c) := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,hs,zero_mul,sub_zero,moment]
  rw [hdif,sum_eq_single_of_mem z hz]
  intro x hx ne
  rw [off x hx ne,sub_self,mul_zero]

theorem layer_cover (hq : q = p ^ e) (d : I → ℕ) (hd : ∀ i, ∃ a, d i = p ^ a)
    (large : q ≤ ∑ i, d i) (B : Finset E) (U V : E → Finset I) (k : ℕ)
    {b : ℕ} (hb : b < q) {z : I → Bool} (hz : z ∈ layer d q b) (c : K)
    (off : ∀ x ∈ layer d q b, x ≠ z → ((hitLabels B U V x).card.choose k : K) = c)
    (gap : ((hitLabels B U V z).card.choose k : K) ≠ c) :
    ∃ F ∈ B.powersetCard k, Disjoint (F.biUnion U) (F.biUnion V) ∧
      freeMass d (F.biUnion U) (F.biUnion V) < q := by
  by_contra! hl
  have hv : moment K B U V d q b k ≠ 0 := by
    rw [defect_value hq d hd large B U V k hb hz c off]
    exact mul_ne_zero (spin_ne z) (sub_ne_zero.mpr gap)
  apply hv
  rw [moment_formula hq d hd B U V k (fun F hf hdj => Nat.le_succ_of_le (hl F hf hdj)) hb]
  apply sum_eq_zero
  intro F hf
  rw [critical]
  exact ite_eq_right fun h => (Nat.ne_of_gt (Nat.lt_succ_of_le (hl F hf h.1))) h.2

theorem layer_rigidity (hq : q = p ^ e) (d : I → ℕ) (hd : ∀ i, ∃ a, d i = p ^ a)
    (large : q ≤ ∑ i, d i) (B : Finset E) (U V : E → Finset I) (k : ℕ)
    {b : ℕ} (hb : b < q) {z : I → Bool} (hz : z ∈ layer d q b) (c : K)
    (off : ∀ x ∈ layer d q b, x ≠ z → ((hitLabels B U V x).card.choose k : K) = c)
    (gap : ((hitLabels B U V z).card.choose k : K) ≠ c)
    (bound : ∀ F ∈ B.powersetCard k, Disjoint (F.biUnion U) (F.biUnion V) →
      q ≤ freeMass d (F.biUnion U) (F.biUnion V) + 1) :
    (∑ F ∈ B.powersetCard k, critical K d q (F.biUnion U) (F.biUnion V)) =
        spin K z * (((hitLabels B U V z).card.choose k : K) - c) ∧
    (∑ F ∈ B.powersetCard k, critical K d q (F.biUnion U) (F.biUnion V)) ≠ 0 := by
  rw [← moment_formula hq d hd B U V k bound hb,defect_value hq d hd large B U V k hb hz c off]
  exact ⟨rfl,mul_ne_zero (spin_ne z) (sub_ne_zero.mpr gap)⟩
end HassePolynomialMethod
