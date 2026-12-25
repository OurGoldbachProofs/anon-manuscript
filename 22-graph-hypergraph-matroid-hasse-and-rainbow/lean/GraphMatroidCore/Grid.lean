import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.Tactic.Linarith

namespace GraphMatroid
open Finset MvPolynomial

/-- Index after compression in powers of Y = X^m. Here q = m*r. -/
def block (m r n : ℕ) := n / m + r * (n % m)

theorem blockBound {m r n : ℕ} (hm : 1 < m) (hr : 0 < r)
    (hn : n + 1 < m * r + m) : block m r n < m * r := by
  have h := Nat.mod_add_div n m
  have h' := Nat.mod_lt n (by omega : 0 < m)
  unfold block
  by_cases hq : n / m < r
  · have hb : 1 + n % m ≤ m := by omega
    nlinarith [Nat.mul_le_mul_left r hb]
  · have hl : r ≤ n / m := Nat.le_of_not_gt hq
    have hu : n / m ≤ r := by
      by_contra! hs
      have h1 := Nat.mul_le_mul_left m (show r + 1 ≤ n / m by omega)
      rw [Nat.mul_add, mul_one] at h1
      omega
    have e := le_antisymm hu hl
    rw [e] at h ⊢
    have hb : 2 + n % m ≤ m := by omega
    nlinarith [Nat.mul_le_mul_left r hb]

theorem firstCollision {m r : ℕ} (hm : 1 < m) (hr : 0 < r) :
    block m r (m * r + m - 1) = m * r ∧ block m r m = 1 := by
  have mp : 0 < m := by omega
  have ht : m * r + m - 1 = m - 1 + m * r := by omega
  have lt : m - 1 < m := by omega
  unfold block
  rw [ht, Nat.add_mul_div_left _ _ mp, Nat.add_mul_mod_self_left, Nat.div_eq_of_lt lt,
    Nat.mod_eq_of_lt lt, Nat.div_self mp, Nat.mod_self]
  constructor
  · rw [zero_add, Nat.mul_sub_left_distrib, mul_one, Nat.add_sub_of_le (by nlinarith)]
    exact mul_comm _ _
  · simp

universe u
variable {K I : Type u} [Field K] [Fintype K] [Fintype I]

theorem blockEval {m r : ℕ} (hq : Fintype.card K = m * r) (x : K) (n : ℕ) :
    (x ^ m) ^ block m r n = x ^ n := by
  unfold block
  rw [pow_add, pow_mul _ r, ← pow_mul x m r, ← hq, FiniteField.pow_card, ← pow_mul,
    ← pow_add, Nat.div_add_mod]

variable {T : Type*} [Fintype T]
noncomputable def packed (m r : ℕ) (d : I → ℕ) : I →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => block m r (d i))

noncomputable def packet (m r : ℕ) (c : T → K) (d : T → I → ℕ) : MvPolynomial I K :=
  ∑ t, monomial (packed m r (d t)) (c t)

def score (c : T → K) (d : T → I → ℕ) (x : I → K) : K :=
  ∑ t, c t * ∏ i, x i ^ d t i

theorem packetEval {m r : ℕ} (hq : Fintype.card K = m * r) (c : T → K)
    (d : T → I → ℕ) (x : I → K) :
    eval (fun i => x i ^ m) (packet m r c d) = score c d x := by
  unfold packet score
  rw [map_sum]
  apply sum_congr rfl
  intro t _
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  congr 1
  exact prod_congr rfl fun i _ => blockEval hq (x i) (d t i)

theorem packetZero {m r : ℕ} (hq : Fintype.card K = m * r)
    (hm : 1 < m) (hr : 0 < r) (c : T → K) (d : T → I → ℕ)
    (hn : ∀ t i, d t i + 1 < m * r + m) :
    packet m r c d = 0 ↔ ∀ x, score c d x = 0 := by
  constructor
  · intro h x
    rw [← packetEval hq, h, map_zero]
  · intro h
    apply MvPolynomial.eq_zero_of_eval_eq_zero
    · intro x
      have hh := packetEval hq c d (fun i => x i ^ r)
      rw [h] at hh
      simpa only [← pow_mul, mul_comm r m, ← hq, FiniteField.pow_card] using hh
    · unfold packet
      apply Submodule.sum_mem
      intro t _
      rw [mem_restrictDegree]
      intro s hs i
      have he := mem_singleton.mp (support_monomial_subset hs)
      rw [he, hq]
      exact Nat.le_sub_one_of_lt (blockBound hm hr (hn t i))

theorem blockCertificate [DecidableEq I] {m r : ℕ} (hq : Fintype.card K = m * r)
    (hm : 1 < m) (hr : 0 < r) (c : T → K) (d : T → I → ℕ)
    (hn : ∀ t i, d t i + 1 < m * r + m) :
    (∃ x, score c d x ≠ 0) ↔
      ∃ a : I →₀ ℕ, (∑ t with packed m r (d t) = a, c t) ≠ 0 := by
  classical
  have he (a : I →₀ ℕ) : (packet m r c d).coeff a =
      ∑ t with packed m r (d t) = a, c t := by
    simp [packet, coeff_monomial, sum_filter]
  rw [← not_forall, ← packetZero hq hm hr c d hn, ← not_forall]
  simp_rw [← he]
  exact not_congr ⟨fun h a => by rw [h]; rfl,
    fun h => MvPolynomial.ext _ _ fun a => by rw [h]; rfl⟩

end GraphMatroid
