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

variable {I N K G : Type*} [Fintype I] [DecidableEq I] [Fintype N] [DecidableEq N]
    [Field K]

def signAt (K : Type*) [Field K] (b : Bool) : K := if b then -1 else 1

omit [DecidableEq N] in
theorem cube_cancel (B : N → ℕ → G → K) (hB : ∀ n a, B n 0 a = 1)
    (v : N → I → Bool → G) (e : N → I → ℕ) (hc : (∑ n, ∑ i, e n i) < Fintype.card I) :
    (∑ x : I → Bool, (∏ i, signAt K (x i)) *
      ∏ n, ∏ i, B n (e n i) (v n i (x i))) = 0 := by
  have h : ∃ i, ∀ n, e n i = 0 := by
    by_contra! hn
    rw [sum_comm] at hc
    have hpos (i : I) (_ : i ∈ univ) : 1 ≤ ∑ n, e n i := by
      obtain ⟨n, h⟩ := hn i
      exact le_trans (Nat.one_le_iff_ne_zero.mpr h)
        (single_le_sum (f := fun n => e n i) (fun _ _ => Nat.zero_le _) (mem_univ n))
    have he := sum_le_sum hpos
    simp only [sum_const, card_univ, smul_eq_mul, mul_one] at he
    exact hc.not_ge he
  obtain ⟨i, hi⟩ := h
  let F := fun j b => signAt K b * ∏ n, B n (e n j) (v n j b)
  have hz : (∏ j, ∑ b, F j b) = 0 := prod_eq_zero (mem_univ i)
    (by simp [F, hi, hB, signAt])
  rw [Fintype.prod_sum] at hz
  convert hz using 1
  apply sum_congr rfl
  intro x _
  unfold F
  rw [prod_mul_distrib, prod_comm (s := (univ : Finset N)) (t := (univ : Finset I))]

theorem cube_balance (d : N → ℕ) (b : N → ℕ → G → K) (hb : ∀ n a, b n 0 a = 1)
    (v : N → I → Bool → G) (f : N → (I → Bool) → K)
    (hf : ∀ n, f n ∈ rowSpan univ (d n) (b n) (v n)) (h : ∑ n, d n < Fintype.card I) :
    (∑ x : I → Bool, (∏ i, signAt K (x i)) * ∏ n, f n x) = 0 := by
  classical
  choose s c e hcost he using fun n => coefficient_list _ _ _ (hf n)
  simp only [he, prod_univ_sum, mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro j hj
  have hz := cube_cancel b hb v (fun n => e n (j n))
    (lt_of_le_of_lt (sum_le_sum fun n _ => hcost n _ (Fintype.mem_piFinset.mp hj n)) h)
  simp only [prod_mul_distrib]
  simp_rw [mul_left_comm _ (∏ n, c n (j n))] 
  rw [← mul_sum, hz, mul_zero]

theorem davenport {p : ℕ} [Fact p.Prime] (r : ℕ) (v : I → N → ZMod (p^r))
    (hn : Fintype.card N * (p^r-1) < Fintype.card I) :
    ∃ S : Finset I, S.Nonempty ∧ ∑ i ∈ S, v i = 0 := by
  classical
  let : NeZero (p^r) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let u := fun n i (t : Bool) => if t then (v i n).val else 0
  let z := ((↑(p^r-1 : ℕ) : ZMod (p^r)) - 0).val
  let f := fun n (x : I → Bool) => (((∑ i, u n i (x i)) + z).choose (p^r-1) : ZMod p)
  have eq (x : I → Bool) : (∏ n, f n x) ≠ 0 ↔ (∑ i ∈ univ.filter (fun j => x j), v i) = 0 := by
    simp only [prod_ne_zero_iff, mem_univ, forall_const, f, z, jet_at, u, Nat.cast_sum,
      apply_ite (Nat.cast : ℕ → ZMod (p^r)), ZMod.natCast_zmod_val, Nat.cast_zero]
    rw [funext_iff]
    simp only [Finset.sum_apply, Pi.zero_apply, sum_filter]
  have hz := cube_balance (fun _ : N => p^r-1)
    (fun _ k (a : ℕ) => (a.choose k : ZMod p)) (by simp) u f
    (fun n => row_of_sum (binomial_law _) _ _ _ _) (by simpa)
  by_contra! h
  rw [sum_eq_single_of_mem (fun _ => false) (mem_univ _)] at hz
  · have hne := (eq (fun _ => false)).mpr (by simp)
    exact hne (by simpa [signAt] using hz)
  intro x _ hx
  have hne : (univ.filter (fun i => x i)).Nonempty := by
    by_contra hh
    exact hx (funext fun i => Bool.eq_false_iff.mpr fun e => hh ⟨i, mem_filter.mpr ⟨mem_univ _,e⟩⟩)
  rw [not_ne_iff.mp (mt (eq x).mp (h _ hne)), mul_zero]

end ZeroSumSliceRank
