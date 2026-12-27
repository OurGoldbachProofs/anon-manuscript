module
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace InterlacingAndEntropy.Interlacing

open Finset Polynomial
variable {d : ℕ} {I : Type} [Fintype I]

def monicList (y : Fin d → ℝ) : ℝ[X] := ∏ j, (X - C (y j))
def mix (r : I → Fin d → ℝ) (w : I → ℝ) : ℝ[X] :=
  ∑ i, C (w i) * monicList (r i)

def Weak (r : I → Fin d → ℝ) : Prop := ∀ j k, j < k → ∀ i l, r i j ≤ r l k
def Strict (r : I → Fin d → ℝ) : Prop := ∀ j k, j < k → ∀ i l, r i j < r l k

theorem eval_list (y : Fin d → ℝ) (x : ℝ) :
    (monicList y).eval x = ∏ j, (x - y j) := by
  simp [monicList, eval_prod]

theorem eval_mix (r : I → Fin d → ℝ) (w : I → ℝ) (x : ℝ) :
    (mix r w).eval x = ∑ i, w i * ∏ j, (x - r i j) := by
  simp [mix, eval_finsetSum, eval_list]

theorem list_deg (y : Fin d → ℝ) : (monicList y).natDegree = d := by simp [monicList]

theorem list_coeff (y : Fin d → ℝ) : (monicList y).coeff d = 1 := by
  have h : (monicList y).Monic := monic_prod_X_sub_C y _
  simpa only [list_deg] using h.coeff_natDegree

theorem interpolate (r : I → Fin d → ℝ) (w : I → ℝ) (hw : ∑ i, w i = 1)
    (y : Fin d → ℝ) (hy : Function.Injective y)
    (hz : ∀ j, (mix r w).eval (y j) = 0) : mix r w = monicList y := by
  classical
  let D := mix r w - monicList y
  have he : D.coeff d = 0 := by
    simp [D, mix, coeff_C_mul, list_coeff, hw]
  have hu : D.natDegree ≤ d := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ (list_deg y).le)
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_mul_le).trans (by simp [list_deg])
  by_contra h
  have hd : D ≠ 0 := sub_ne_zero.mpr h
  have hl : d ≤ D.natDegree := by
    have hi : (univ.image y).val ⊆ D.roots := by
      intro x hx
      obtain ⟨j, _, rfl⟩ := mem_image.mp (show x ∈ univ.image y from hx)
      rw [mem_roots hd, IsRoot.def]
      simp only [D, eval_sub, hz, eval_list, prod_eq_zero (f := fun k => y j - y k) (mem_univ j) (sub_self (y j)), sub_zero]
    simpa [card_image_of_injective _ hy] using card_le_degree_of_subset_roots hi
  exact (leadingCoeff_ne_zero.mpr hd) (by rw [leadingCoeff, le_antisymm hu hl, he])

def orient (j k : Fin d) : ℝ := if j < k then -1 else 1

theorem sign_window (j : Fin d) (r : Fin d → ℝ) (x : ℝ)
    (hl : ∀ k, k < j → r k ≤ x) (hu : ∀ k, j < k → x ≤ r k) :
    ∃ a : ℝ, 0 ≤ a ∧ (∏ k, orient j k) * (∏ k, (x - r k)) = (x - r j) * a := by
  refine ⟨∏ k ∈ univ.erase j, (orient j k * (x - r k)), prod_nonneg ?_, ?_⟩
  · intro k hk
    rcases lt_or_gt_of_ne (mem_erase.mp hk).1 with h | h
    · simp [orient, h.not_gt, hl k h]
    · simp [orient, h, hu k h]
  · rw [← prod_mul_distrib, ← mul_prod_erase _ _ (mem_univ j)]
    simp [orient]

theorem in_window (r : I → Fin d → ℝ) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    {l u : Fin d → ℝ} (hl : ∀ j i, l j ≤ r i j) (hu : ∀ j i, r i j ≤ u j)
    (hs : ∀ j k, j < k → u j ≤ l k) (hlu : l ≤ u) (j : Fin d) :
    ∃ x ∈ Set.Icc (l j) (u j), (mix r w).eval x = 0 := by
  let s := ∏ k, orient j k
  have hn : s ≠ 0 := prod_ne_zero_iff.mpr fun k _ => by unfold orient; split <;> norm_num
  have e (x : ℝ) : s * (mix r w).eval x =
      ∑ i, w i * (s * (∏ k, (x - r i k))) := by
    rw [eval_mix, mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  have low : s * (mix r w).eval (l j) ≤ 0 := by
    rw [e]
    apply sum_nonpos
    intro i _
    obtain ⟨a, ha, he⟩ := sign_window j (r i) (l j)
      (fun k h => (hu k i).trans (hs k j h))
      (fun k h => (hlu j).trans ((hs j k h).trans (hl k i)))
    exact mul_nonpos_of_nonneg_of_nonpos (hw i)
      (he.trans_le (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hl j i)) ha))
  have high : 0 ≤ s * (mix r w).eval (u j) := by
    rw [e]
    apply sum_nonneg
    intro i _
    obtain ⟨a, ha, he⟩ := sign_window j (r i) (u j)
      (fun k h => (hu k i).trans ((hs k j h).trans (hlu j)))
      (fun k h => (hs j k h).trans (hl k i))
    exact mul_nonneg (hw i) ((mul_nonneg (sub_nonneg.mpr (hu j i)) ha).trans_eq he.symm)
  obtain ⟨x, hx, hz⟩ := intermediate_value_Icc (f := fun x => s * (mix r w).eval x)
    (hlu j) (continuous_const.mul (mix r w).continuous).continuousOn ⟨low, high⟩
  exact ⟨x, hx, (mul_eq_zero.mp hz).resolve_left hn⟩

end InterlacingAndEntropy.Interlacing
