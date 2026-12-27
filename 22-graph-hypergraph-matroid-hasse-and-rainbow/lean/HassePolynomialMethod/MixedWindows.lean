import HassePolynomialMethod.FrobeniusWindow
import HassePolynomialMethod.ProductJets

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace HassePolynomialMethod
open Polynomial Finset

variable {I T K : Type*} [Field K] [Fintype T] [Fintype I]

theorem J_sum (g : K[X]) (m : ℕ) (u : T → K) (P : T → K[X]) :
    J m g (∑ t, u t • P t) = ∑ t, u t • J m g (P t) := by
  unfold J
  simp only [map_sum,map_smul,Finset.mul_sum,Finset.smul_sum,mul_smul_comm]
  rw [sum_comm]

/-- Simultaneously apply different raw truncations to the tensor factors. -/
def transformed (k : I → ℕ) (g : I → K[X]) (c : T → K) (P : I → T → K[X])
    (d : I → ℕ) : K :=
  tensor c (fun i t j => (J (k i + 1) (g i) (P i t)).coeff j) d

theorem simultaneous (S : I → Finset K) (k : I → ℕ)
    (h : ∀ i, Straight (nodePoly (S i)) (k i+1)) (c : T → K) (P : I → T → K[X])
    (hS : ∀ i, 0 < (S i).card)
    (hd : ∀ i t, (P i t).natDegree < (S i).card + k i) :
    (∀ d, transformed k (fun i => nodePoly (S i)) c P d = 0) ↔
      ∀ a : I → K, (∀ i, a i ∈ S i) → (∑ t, c t * ∏ i, (P i t).eval (a i)) = 0 := by
  classical
  let L (i : I) (t : T) (x : K) := (P i t).eval x
  let U (i : I) (t : T) (x : K) := if x ∈ S i then L i t x else 0
  have line (i : I) (u : T → K) :
      (∀ j, ∑ t, u t * (J (k i+1) (nodePoly (S i)) (P i t)).coeff j = 0) ↔
        ∀ x, ∑ t, u t * U i t x = 0 := by
    have hdeg : (∑ t, u t • P i t).natDegree < (S i).card + k i := by
      refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le (n := (S i).card + k i - 1)
        _ _ (fun t _ => (natDegree_smul_le _ _).trans (Nat.le_sub_one_of_lt (hd i t)))) ?_
      have := hS i
      omega
    rw [coeff_zero_iff u (fun t => J _ _ (P i t)),← J_sum, straight_window (apart_field _) (h i) _ hdeg]
    simp only [eval_finsetSum,eval_smul,smul_eq_mul]
    constructor
    · intro f a
      by_cases ha : a ∈ S i
      · simpa [U,ha,L] using f a ha
      · simp [U,ha]
    · intro f a ha
      simpa [U,L,ha] using f a
  exact (tensor_iff _ U line c).trans (masked_iff L (fun i a => a ∈ S i) c)

theorem mixed_fields {p : ℕ} [Fact p.Prime] [CharP K p] (S : I → Finset K)
    (e k : I → ℕ) (hs : ∀ i, (S i).card = p ^ e i) (hq : ∀ i, 1 < p ^ e i)
    (hf : ∀ i, ∀ a ∈ S i, a ^ (p ^ e i) = a) (hk : ∀ i, k i < p ^ e i)
    (c : T → K) (P : I → T → K[X])
    (hd : ∀ i t, (P i t).natDegree < p ^ e i + k i) :
    (∃ d, transformed k (fun i => X ^ (p ^ e i) - X) c P d ≠ 0) ↔
      ∃ a : I → K, (∀ i, a i ∈ S i) ∧ (∑ t, c t * ∏ i, (P i t).eval (a i)) ≠ 0 := by
  have eq (i : I) := node_frob (hq i) (hs i) (hf i)
  have H := simultaneous S k (fun i => by rw [eq]; exact frob_straight (hk i)) c P
    (fun i => by rw [hs]; exact (hq i).trans' Nat.zero_lt_one)
    (fun i t => by rw [hs]; exact hd i t)
  simp_rw [eq] at H
  simpa only [not_imp,not_forall,exists_prop] using not_congr H
end HassePolynomialMethod
