module
public import ZeroSumSliceRank.TensorProductBound
public import ZeroSumSliceRank.ResidueJets

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

open Finset
namespace ZeroSumSliceRank

variable {I N A K : Type*} [Fintype I] [Fintype N] [DecidableEq N]
  [Field K] [Fintype K] {p : ℕ} [Fact p.Prime]

def ConstantTuple (x : I → A) : Prop := ∀ i j, x i = x j

def Induced (D : Finset A) (P : (I → A) → Prop) : Prop :=
  ∀ x, (∀ i, x i ∈ D) → (P x ↔ ConstantTuple x)

theorem field_cost (hi : 1 < Fintype.card I) (D : Finset A)
    (v : I → A → N → K) (b : N → K) (t : I → ℕ)
    (ht : (∑ _ : N, (Fintype.card K - 1)) < ∑ i, (t i + 1))
    (h : Induced D (fun x => (∑ i, v i (x i)) = b)) :
    D.card ≤ budget (fun _ : N => Fintype.card K - 1) t := by
  classical
  apply tensor_product_bound hi _ t ht D (fun _ k a => a ^ k)
    (fun n i a => v i a n) (fun n x =>
      1 - ((∑ i, v i (x i) n) + -b n) ^ (Fintype.card K - 1))
    (fun n => field_indicator _ _ _)
  intro x hx
  have nz (a z : K) : 1 - (a + -z) ^ (Fintype.card K-1) ≠ 0 ↔ a = z := by
    by_cases e : a = z
    · have ht' : Fintype.card K - 1 ≠ 0 := by have := Fintype.one_lt_card (α := K); omega
      simp [e, ht']
    have hne : a + -z ≠ 0 := by rwa [← sub_eq_add_neg, sub_ne_zero]
    simp [FiniteField.pow_card_sub_one_eq_one _ hne, e]
  simp only [prod_ne_zero_iff, mem_univ, forall_const, nz]
  simpa only [funext_iff, Finset.sum_apply, ConstantTuple] using h x (fun i => hx i (mem_univ _))

theorem field_matching {n : ℕ} (hi : 1 < Fintype.card I) (D : Finset A)
    (v : I → A → Fin n → K) (b : Fin n → K)
    (h : Induced D (fun x => (∑ i, v i (x i)) = b)) :
    D.card ≤ Fintype.card I * M (Fintype.card K) n (Fintype.card I) := by
  rw [← balanced_budget]
  exact field_cost hi D v b _ (balanced_cost _ _ hi) h

theorem cyclic_cost (r : ℕ) (hi : 1 < Fintype.card I) (D : Finset A)
    (v : I → A → N → ZMod (p^r)) (b : N → ZMod (p^r)) (t : I → ℕ)
    (ht : (∑ _ : N, (p^r - 1)) < ∑ i, (t i + 1))
    (h : Induced D (fun x => (∑ i, v i (x i)) = b)) :
    D.card ≤ budget (fun _ : N => p^r - 1) t := by
  classical
  let : NeZero (p^r) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let z := fun n => ((↑(p^r-1 : ℕ) : ZMod (p^r)) - b n).val
  let u := fun n i a => (v i a n).val
  apply tensor_product_bound hi _ t ht D
    (fun _ k (a : ℕ) => (a.choose k : ZMod p)) u
    (fun n x => (((∑ i, u n i (x i)) + z n).choose (p^r-1) : ZMod p))
    (fun n => row_of_sum (binomial_law _) _ _ _ _)
  intro x hx
  simp only [prod_ne_zero_iff, mem_univ, forall_const, u, z, jet_at, Nat.cast_sum,
    ZMod.natCast_zmod_val]
  simpa only [funext_iff, Finset.sum_apply, ConstantTuple] using h x (fun i => hx i (mem_univ _))

theorem cyclic_matching {n : ℕ} (r : ℕ) (hi : 1 < Fintype.card I) (D : Finset A)
    (v : I → A → Fin n → ZMod (p^r)) (b : Fin n → ZMod (p^r))
    (h : Induced D (fun x => (∑ i, v i (x i)) = b)) :
    D.card ≤ Fintype.card I * M (p^r) n (Fintype.card I) := by
  rw [← balanced_budget]
  exact cyclic_cost r hi D v b _ (balanced_cost _ _ hi) h

end ZeroSumSliceRank
