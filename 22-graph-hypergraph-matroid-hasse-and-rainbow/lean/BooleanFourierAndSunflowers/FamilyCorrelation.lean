module
public import Mathlib.Combinatorics.SetFamily.FourFunctions
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BooleanFourierAndSunflowers.Family
open Finset
open scoped FinsetFamily

variable {n : ℕ} {α β γ δ μ : Finset (Fin n) → ℝ} {A B : Finset (Finset (Fin n))}

/-- The local hypothesis need only hold on the rectangle being summed. -/
theorem fourFunctions (ha : 0 ≤ α) (hb : 0 ≤ β) (hc : 0 ≤ γ) (hd : 0 ≤ δ)
    (h : ∀ s ∈ A, ∀ t ∈ B, α s * β t ≤ γ (s ∪ t) * δ (s ∩ t)) :
    (∑ s ∈ A, α s) * ∑ s ∈ B, β s ≤ (∑ s ∈ A ⊻ B, γ s) * ∑ s ∈ A ⊼ B, δ s := by
  let a := fun s => if s ∈ A then α s else 0
  let b := fun s => if s ∈ B then β s else 0
  have ha' : 0 ≤ a := fun s => by change 0 ≤ ite _ _ _; split; exact ha s; exact le_rfl
  have hb' : 0 ≤ b := fun s => by change 0 ≤ ite _ _ _; split; exact hb s; exact le_rfl
  have hp : ∀ s t, a s * b t ≤ δ (s ∩ t) * γ (s ∪ t) := by
    intro s t
    have hz := mul_nonneg (show 0 ≤ δ (s ∩ t) from hd _) (show 0 ≤ γ (s ∪ t) from hc _)
    by_cases hs : s ∈ A
    · by_cases ht : t ∈ B
      · simpa [a, b, hs, ht, mul_comm (γ _)] using h s hs t ht
      · simpa [b, ht] using hz
    · simpa [a, hs] using hz
  have p := (univ : Finset (Fin n)).four_functions_theorem ha' hb' hd hc
    (fun s _ t _ => hp s t) (𝒜 := A) (ℬ := B) (by simp) (by simp)
  rw [mul_comm (∑ s ∈ A ⊻ B, γ s)]
  rwa [show ∑ s ∈ A, a s = ∑ s ∈ A, α s from sum_congr rfl fun s hs => ite_eq_left hs,
    show ∑ s ∈ B, b s = ∑ s ∈ B, β s from sum_congr rfl fun s hs => ite_eq_left hs] at p

theorem fkgWeighted (hm : 0 ≤ μ)
    (hl : ∀ s t, μ s * μ t ≤ μ (s ∩ t) * μ (s ∪ t))
    (ha : 0 ≤ α) (hb : 0 ≤ β) (ia : Monotone α) (ib : Monotone β) :
    (∑ s, μ s * α s) * ∑ s, μ s * β s ≤ (∑ s, μ s) * ∑ s, μ s * (α s * β s) :=
  fkg α β μ hm ha hb ia ib hl

theorem harrisWeighted (hm : 0 ≤ μ)
    (hl : ∀ s t, μ s * μ t ≤ μ (s ∩ t) * μ (s ∪ t))
    (ia : IsUpperSet (A : Set (Finset (Fin n)))) (ib : IsUpperSet (B : Set (Finset (Fin n)))) :
    (∑ s ∈ A, μ s) * ∑ s ∈ B, μ s ≤ (∑ s, μ s) * ∑ s ∈ A ∩ B, μ s := by
  have h := fourFunctions hm hm hm hm (A := A) (B := B)
    (fun s _ t _ => by rw [mul_comm (μ (s ∪ t))]; exact hl s t)
  rw [mul_comm (∑ s, μ s)]
  refine h.trans (mul_le_mul (sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => hm i)
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hm i)
    (sum_nonneg fun i _ => hm i) (sum_nonneg fun i _ => hm i))
  intro s hs
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_sups.mp hs
  exact mem_inter.mpr ⟨ia le_sup_left ha, ib le_sup_right hb⟩

theorem harrisOpposite (hm : 0 ≤ μ)
    (hl : ∀ s t, μ s * μ t ≤ μ (s ∩ t) * μ (s ∪ t))
    (ia : IsUpperSet (A : Set (Finset (Fin n)))) (ib : IsLowerSet (B : Set (Finset (Fin n)))) :
    (∑ s, μ s) * ∑ s ∈ A ∩ B, μ s ≤ (∑ s ∈ A, μ s) * ∑ s ∈ B, μ s := by
  have ib' : IsUpperSet ((Bᶜ : Finset _) : Set (Finset (Fin n))) := by
    rwa [coe_compl, isUpperSet_compl]
  have h := harrisWeighted hm hl ia ib'
  have hp : ∑ s ∈ A ∩ Bᶜ, μ s = (∑ s ∈ A, μ s) - ∑ s ∈ A ∩ B, μ s := by
    rw [eq_sub_iff_add_eq, ← sum_union (by simp [disjoint_left]; grind), ← inter_union_distrib_left]
    simp
  rw [hp, eq_sub_iff_add_eq.mpr (sum_compl_add_sum B μ)] at h
  linarith

def atom (i : Fin 2) (s : Finset (Fin 2)) : ℕ := if s = {i} then 1 else 0
def singletonsOnly (s : Finset (Fin 2)) : ℕ := if #s = 1 then 1 else 0

theorem oneMissingPair :
    (∀ s t, atom 0 s * atom 1 t > singletonsOnly (s ∪ t) * singletonsOnly (s ∩ t) ↔
      s = {0} ∧ t = {1}) ∧
    (∑ s ∈ {{0}}, atom 0 s) * ∑ t ∈ {{1}}, atom 1 t >
      (∑ s ∈ {{0}} ⊻ {{1}}, singletonsOnly s) * ∑ t ∈ {{0}} ⊼ {{1}}, singletonsOnly t ∧
    singletonsOnly {0} * singletonsOnly {1} >
      singletonsOnly ({0} ∪ {1}) * singletonsOnly ({0} ∩ {1}) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s t
    by_cases hs : s = {0}
    · by_cases ht : t = {1}
      · subst s t; decide
      · simp [atom, ht]
    · simp [atom, hs]
  · rw [singleton_sups_singleton, singleton_infs_singleton, sum_singleton, sum_singleton,
        sum_singleton, sum_singleton]
    decide
  · decide

end BooleanFourierAndSunflowers.Family
