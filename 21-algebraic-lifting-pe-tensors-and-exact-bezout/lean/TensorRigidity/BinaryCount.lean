import TensorRigidity.MinorCard
import TensorRigidity.BinaryOrbit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace TensorRigidity.Binary
open Equiv Finset Minor
open scoped Classical Pointwise

variable {G J m α E : Type} {r : ℕ}

theorem stage_product (y : α → E → ZMod 2) (v : m → E → ZMod 2)
    (hv : ∀ i, v i ∈ stage y) (S : Finset m) :
    (∏ i ∈ S, v i) ∈ stage y ^ S.card := by
  induction S using Finset.induction_on with
  | empty =>
    rw [prod_empty, card_empty, pow_zero]
    exact Submodule.one_le.mp le_rfl
  | @insert i S hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi, pow_succ']
    exact Submodule.mul_mem_mul (hv _) ih

variable [Fintype m]

theorem erase_degree (y : α → E → ZMod 2) (v : m → E → ZMod 2)
    (hv : ∀ i, v i ∈ stage y) (i : m)
    (he : v i = 1 ∨ ∃ j, i ≠ j ∧ v i = v j) :
    (∏ j, v j) ∈ stage y ^ (Fintype.card m - 1) := by
  have hp : (∏ j, v j) = ∏ j ∈ univ.erase i, v j := by
    rw [← mul_prod_erase univ _ (mem_univ i)]
    rcases he with e|⟨j,h,e⟩
    · rw [e, one_mul]
    funext t
    simp only [Pi.mul_apply, Finset.prod_apply]
    rcases bit (v i t) with h0|h1
    · have hz : v j t = 0 := e ▸ h0
      rw [prod_eq_zero (f := fun k => v k t) (mem_erase.mpr ⟨h.symm, mem_univ j⟩) hz, mul_zero]
    · rw [h1, one_mul]
  rw [hp]
  simpa only [card_erase_of_mem (mem_univ i), card_univ] using
    stage_product y v hv (univ.erase i)

omit [Fintype m] in
theorem squarefree (y : α → E → ZMod 2) (v : m → E → ZMod 2)
    (hv : ∀ i, v i ∈ Set.range (fun j : Option α => j.elim 1 y)) (u : Finset m) :
    ∃ s : Finset α, s.card ≤ u.card ∧ (∏ i ∈ s, y i) = ∏ i ∈ u, v i := by
  induction u using Finset.induction_on with
  | empty => exact ⟨∅,le_rfl,by simp⟩
  | @insert i u hi ih =>
    obtain ⟨s,hs,he⟩ := ih
    rw [prod_insert hi, card_insert_of_notMem hi, ← he]
    obtain ⟨j,hj⟩ := hv i
    rw [← hj]
    cases j with
    | none => exact ⟨s,by omega, (one_mul _).symm⟩
    | some a =>
      by_cases ha : a ∈ s
      · refine ⟨s,by omega,?_⟩
        change _ = y a * _
        funext t
        simp only [Pi.mul_apply, Finset.prod_apply]
        rcases bit (y a t) with h|h
        · rw [prod_eq_zero (f := fun k => y k t) ha h, mul_zero]
        · rw [h, one_mul]
      · exact ⟨insert a s,by rw [card_insert_of_notMem ha]; omega,prod_insert ha⟩

variable [Fintype α] [Fintype E]

theorem binary_card (y : α → E → ZMod 2)
    (hy : Function.Injective fun t => fun i => y i t)
    (h : stage y ^ (r+1) ≤ stage y ^ r) :
    Fintype.card E ≤ ∑ j ∈ range (r+1), (Fintype.card α).choose j := by
  let S := (range (r+1)).biUnion (fun j => powersetCard j (univ : Finset α))
  let f : S → E → ZMod 2 := fun s => ∏ i ∈ s.val, y i
  have H : Submodule.span (ZMod 2) (Set.range f) = ⊤ := by
    rw [eq_top_iff, ← stage_full y hy r h]
    conv_lhs => rw [stage, Submodule.span_pow]
    apply Submodule.span_mono
    intro x hx
    obtain ⟨v,hv,rfl⟩ := Set.mem_pow_iff_prod.mp hx
    obtain ⟨s,hs,he⟩ := squarefree y v hv univ
    rw [card_univ, Fintype.card_fin] at hs
    exact ⟨⟨s,mem_biUnion.mpr ⟨s.card,mem_range.mpr (by omega),
      mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩⟩,he⟩
  have hh := finrank_le_of_span_eq_top H
  rw [Module.finrank_pi, Fintype.card_coe] at hh
  exact hh.trans (card_biUnion_le.trans (le_of_eq (by simp [card_powersetCard])))

end TensorRigidity.Binary
