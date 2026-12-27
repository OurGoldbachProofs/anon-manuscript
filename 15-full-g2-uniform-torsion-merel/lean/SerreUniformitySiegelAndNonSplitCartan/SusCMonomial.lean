import SerreUniformitySiegelAndNonSplitCartan.SusCSplit
import SerreUniformitySiegelAndNonSplitCartan.SusCMirror

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan.Cartan

open Matrix
variable {k : Type*} [Field k]

variable [NeZero (2 : k)]

theorem split_cosets (g : GL (Fin 2) k)
    (h : g ∈ Subgroup.normalizer (split k : Set (GL (Fin 2) k))) :
    g ∈ split k ∨ g * (swap k)⁻¹ ∈ split k := by
  let y := g * mirror k * g⁻¹
  have hy : y ∈ split k := (Subgroup.mem_normalizer_iff.mp h _).mp ⟨rfl,rfl⟩
  have h1 : y.val 1 0 = 0 := hy.1
  have h2 : y.val 0 1 = 0 := hy.2
  have ht : y.val.trace = 0 := by
    change (g.val * (mirror k).val * (g⁻¹).val).trace = 0
    rw [Matrix.trace_mul_cycle, show (g⁻¹).val * g.val = 1 from g.inv_val, one_mul]
    change (!![(1:k),0;0,-1]).trace = 0
    simp [Matrix.trace, Fin.sum_univ_two]
  simp [Matrix.trace, Fin.sum_univ_two] at ht
  have hd : y.val 1 1 = - y.val 0 0 := by linear_combination ht
  have e : y.val * g.val = g.val * !![1,0;0,-1] :=
    congrArg Units.val (inv_mul_cancel_right (g * mirror k) g)
  have e00 := congrArg (fun M => M 0 0) e
  have e01 := congrArg (fun M => M 0 1) e
  have e10 := congrArg (fun M => M 1 0) e
  have e11 := congrArg (fun M => M 1 1) e
  simp [Matrix.mul_apply, Fin.sum_univ_two,h1,h2,hd] at e00 e01 e10 e11
  by_cases ha : y.val 0 0 = 1
  · left
    rw [ha,one_mul] at e01
    rw [ha,one_mul] at e10
    exact ⟨mul_left_cancel₀ (NeZero.ne (2:k)) (by linear_combination -e10),
      mul_left_cancel₀ (NeZero.ne (2:k)) (by linear_combination e01)⟩
  · right
    have h00 : g.val 0 0 = 0 := by
      apply (mul_eq_zero.mp (show (y.val 0 0 - 1) * g.val 0 0 = 0 by
        linear_combination e00)).resolve_left (sub_ne_zero.mpr ha)
    have h11 : g.val 1 1 = 0 := by
      apply (mul_eq_zero.mp (show (y.val 0 0 - 1) * g.val 1 1 = 0 by
        linear_combination e11)).resolve_left (sub_ne_zero.mpr ha)
    rw [swap_inv]
    change (g.val * !![(0:k),1;1,0]) 1 0 = 0 ∧ (g.val * !![(0:k),1;1,0]) 0 1 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, h00,h11]

theorem split_normalizer_order :
    Nat.card (Subgroup.normalizer (split k : Set (GL (Fin 2) k))) =
      2 * (Nat.card k - 1) ^ 2 := by
  have hn : swap k ∉ split k := fun h => one_ne_zero (α := k) h.1
  rw [card_doubled _ _ swap_normalizes hn split_cosets, split_order]

theorem split_normalizer_index [Finite k] :
    (Subgroup.normalizer (split k : Set (GL (Fin 2) k))).index * 2 =
      Nat.card k * (Nat.card k + 1) := by
  apply linear_index
  rw [split_normalizer_order, linear_order]
  obtain ⟨q,hq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.card_pos (α := k)).ne'
  rw [hq,Nat.succ_eq_add_one, Nat.add_sub_cancel, add_sq, one_pow, Nat.add_sub_cancel]
  ring

end SerreUniformitySiegelAndNonSplitCartan.Cartan
