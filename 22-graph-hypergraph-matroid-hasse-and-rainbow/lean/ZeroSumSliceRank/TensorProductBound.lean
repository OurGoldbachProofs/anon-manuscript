module
public import ZeroSumSliceRank.CostBoxes
public import ZeroSumSliceRank.AdditionLaws

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

open Finset
namespace ZeroSumSliceRank

variable {I N A G K : Type*} [Fintype I] [Fintype N] [DecidableEq N] [Field K]

theorem coefficient_list (d : ℕ) (b : ℕ → G → K) (v : I → A → G)
    {f : (I → A) → K} (h : f ∈ rowSpan univ d b v) :
    ∃ (s : Finset ((I → A) → K)) (c : ((I → A) → K) → K)
      (e : ((I → A) → K) → I → ℕ),
      (∀ j ∈ s, ∑ i, e j i ≤ d) ∧
      ∀ x, f x = ∑ j ∈ s, c j * ∏ i, b (e j i) (v i (x i)) := by
  classical
  obtain ⟨c, s, hs, _, he⟩ := Submodule.mem_span_iff_exists_finset_subset.mp h
  choose! e hd eq using fun j (hj : j ∈ s) => hs hj
  refine ⟨s, c, e, hd, fun x => ?_⟩
  rw [← he, Finset.sum_apply]
  apply sum_congr rfl
  intro j hj
  rw [Pi.smul_apply, smul_eq_mul, congrFun (eq j hj) x]

theorem tensor_product_bound [DecidableEq I] (hi : 1 < Fintype.card I)
    (d : N → ℕ) (t : I → ℕ) (ht : (∑ j, d j) < ∑ i, (t i + 1))
    (D : Finset A) (b : N → ℕ → G → K) (v : N → I → A → G)
    (f : N → (I → A) → K) (hf : ∀ n, f n ∈ rowSpan univ (d n) (b n) (v n))
    (hd : PureDiagonal univ D (fun x => ∏ n, f n x)) : D.card ≤ budget d t := by
  classical
  choose s c e hcost he using fun n => coefficient_list _ _ _ (hf n)
  let B := fun i (w : N → ℕ) a => ∏ n, b n (w n) (v n i a)
  apply monomial_bound hi d t ht D (Fintype.piFinset s)
    (fun j => ∏ n, c n (j n)) B (fun j n => e n (j n))
    (fun j hj n => hcost n _ (Fintype.mem_piFinset.mp hj n))
  convert hd using 1
  funext x
  simp only [he, prod_univ_sum]
  apply sum_congr rfl
  intro j _
  unfold B
  rw [prod_mul_distrib, prod_comm (s := univ) (t := (univ : Finset I))]

def M (q n k : ℕ) : ℕ :=
  (boxWords (fun _ : Fin n => q-1) (n * (q-1) / k)).card

theorem balanced_cost (q n : ℕ) (hi : 1 < Fintype.card I) :
    (∑ _ : Fin n, (q-1)) < ∑ _ : I, (n*(q-1)/Fintype.card I + 1) := by
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [mul_comm (Fintype.card I), ← Nat.div_lt_iff_lt_mul (by omega)]
  omega

theorem balanced_budget (q n : ℕ) :
    budget (fun _ : Fin n => q-1) (fun _ : I => n*(q-1)/Fintype.card I) =
      Fintype.card I * M q n (Fintype.card I) := by
  simp [budget, M]

end ZeroSumSliceRank
