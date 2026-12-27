module
public import Mathlib

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

open Finset
namespace ZeroSumSliceRank

open Submodule Polynomial
variable {G K I A : Type*} [AddCommMonoid G] [Field K]

def AdditionLaw (b : ℕ → G → K) : Prop :=
  ∀ d, ∃ c : ℕ → K, ∀ x y, b d (x + y) =
    ∑ k ∈ range (d+1), c k * b k x * b (d-k) y

theorem ordinary_law (K : Type*) [Field K] :
    AdditionLaw (fun i (a : K) => a ^ i) := by
  intro d
  refine ⟨fun k => d.choose k, fun x y => ?_⟩
  dsimp
  rw [add_pow]
  apply sum_congr rfl
  intros
  ring

theorem binomial_law (K : Type*) [Field K] :
    AdditionLaw (fun i (a : ℕ) => (a.choose i : K)) := by
  intro d
  refine ⟨fun _ => 1, fun x y => ?_⟩
  dsimp only
  rw [Nat.add_choose_eq, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => x.choose i * y.choose j)]
  simp

def rowSpan (s : Finset I) (d : ℕ) (b : ℕ → G → K) (v : I → A → G) :
    Submodule K ((I → A) → K) :=
  span K {f | ∃ e : I → ℕ, (∑ i ∈ s, e i) ≤ d ∧
    f = fun x => ∏ i ∈ s, b (e i) (v i (x i))}

omit [AddCommMonoid G] in
theorem row_insert [DecidableEq I] (s : Finset I) (b : ℕ → G → K) (v : I → A → G)
    (i : I) (hi : i ∉ s) (k d : ℕ) (hk : k ≤ d)
    {f : (I → A) → K} (hf : f ∈ rowSpan s (d-k) b v) :
    (fun x => b k (v i (x i)) * f x) ∈ rowSpan (insert i s) d b v := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨e, he, rfl⟩ := hg
    have eq (j : I) (hj : j ∈ s) : Function.update e i k j = e j :=
      Function.update_of_ne (by grind) _ _
    refine subset_span ⟨Function.update e i k, ?_, ?_⟩
    · rw [sum_insert hi, Function.update_self, sum_congr rfl eq]
      change s.sum e ≤ d-k at he
      omega
    funext x
    rw [prod_insert hi, Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [eq j hj]
  | zero => simp only [Pi.zero_apply, mul_zero]
            exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    simpa only [Pi.add_apply, mul_add, ← Pi.add_def] using
      (rowSpan (insert i s) d b v).add_mem hx hy
  | smul a x _ hx =>
    convert (rowSpan (insert i s) d b v).smul_mem a hx using 1
    ext
    simp [mul_left_comm]

theorem row_of_sum {b : ℕ → G → K} (law : AdditionLaw b)
    (s : Finset I) (v : I → A → G) (z : G) (d : ℕ) :
    (fun x => b d ((∑ i ∈ s, v i (x i)) + z)) ∈ rowSpan s d b v := by
  classical
  induction s using Finset.induction_on generalizing d with
  | empty =>
    have h : (fun _ : I → A => (1 : K)) ∈ rowSpan ∅ d b v :=
      subset_span ⟨fun _ => 0, by simp, by simp⟩
    simpa [Pi.smul_def] using (rowSpan ∅ d b v).smul_mem (b d z) h
  | @insert i s hi ih =>
    obtain ⟨c, hc⟩ := law d
    have e : (fun x : I → A => b d ((∑ j ∈ insert i s, v j (x j)) + z)) =
        ∑ k ∈ range (d+1), c k • (fun x : I → A =>
          b k (v i (x i)) * b (d-k) ((∑ j ∈ s, v j (x j)) + z)) := by
      ext x
      simp only [sum_insert hi, add_assoc, hc, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [e]
    apply Submodule.sum_mem
    intro k hk
    exact Submodule.smul_mem _ _ (row_insert s b v i hi k d
      (Nat.le_of_lt_succ (mem_range.mp hk)) (ih (d-k)))

theorem field_indicator [Fintype K] (s : Finset I) (v : I → A → K) (z : K) :
    (fun x => 1 - ((∑ i ∈ s, v i (x i)) + z) ^ (Fintype.card K - 1)) ∈
      rowSpan s (Fintype.card K - 1) (fun k a => a ^ k) v := by
  have h : (fun _ : I → A => (1 : K)) ∈
      rowSpan s (Fintype.card K - 1) (fun k a => a ^ k) v :=
    subset_span ⟨fun _ => 0, by simp, by simp⟩
  exact Submodule.sub_mem _ h (row_of_sum (ordinary_law K) s v z _)

end ZeroSumSliceRank
