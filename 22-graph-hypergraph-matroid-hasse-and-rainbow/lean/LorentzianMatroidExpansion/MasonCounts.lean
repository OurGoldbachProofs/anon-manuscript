module
public import LorentzianMatroidExpansion.MasonIndepExchange
public import Mathlib.Data.Finset.Powerset

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace LorentzianMatroidExpansion
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

theorem pointed_sum (k : ℕ) (f : Finset I → ℝ) :
    (∑ i : I, ∑ s ∈ (univ.powersetCard k : Finset (Finset I)) with i ∉ s, f (insert i s)) =
    ((k : ℝ)+1) * ∑ s ∈ univ.powersetCard (k+1), f s := by
  have e (i : I) : (∑ s ∈ (univ.powersetCard k : Finset (Finset I)) with i ∉ s,
      f (insert i s)) = ∑ s ∈ univ.powersetCard (k+1) with i ∈ s, f s := by
    apply sum_bij (fun s _ => insert i s)
    · intro s hs
      obtain ⟨hk,hi⟩ := mem_filter.mp hs
      simp [card_insert_of_notMem hi,mem_powersetCard_univ.mp hk]
    · intro s hs t ht hst
      simpa [erase_insert (mem_filter.mp hs).2,erase_insert (mem_filter.mp ht).2]
        using congrArg (fun u : Finset I => u.erase i) hst
    · intro t ht
      obtain ⟨hk,hi⟩ := mem_filter.mp ht
      exact ⟨t.erase i,by simp [card_erase_of_mem hi,mem_powersetCard_univ.mp hk],insert_erase hi⟩
    · intro s _; rfl
  simp_rw [e,sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  rw [sum_ite_mem]
  simp [mem_powersetCard_univ.mp hs]

def activity (w : Vec I) : Vec (Option I) := fun j => j.elim 0 w

omit [Fintype I] in
theorem insert_weight (M : Matroid I) (s : Multiset (Option I)) (w : Vec I)
    (t : Finset I) (i : I) :
    w i * ((∏ j ∈ t, w j) * indepTable M (t.val.map some + (some i ::ₘ s))) =
    if i ∉ t then (∏ j ∈ insert i t, w j) * indepTable M ((insert i t).val.map some + s)
    else 0 := by
  by_cases hi : i ∈ t
  · have e : ¬ Eligible M (some i ::ₘ (t.val.map some + s)) := by
      rw [eligible_some]
      exact fun h => h.2.1 ((mem_selected _).mpr (by simp [hi]))
    simp [hi,indepTable,e]
  simp [hi, insert_val_of_notMem hi,prod_insert hi,mul_assoc]

theorem expand_ordered (M : Matroid I) (k : ℕ) (s : Multiset (Option I)) (w : Vec I) :
    mix (indepTable M) (List.replicate k (activity w)) s =
      (k.factorial : ℝ) * ∑ t ∈ univ.powersetCard k,
        (∏ i ∈ t, w i) * indepTable M (t.val.map some + s) := by
  induction k generalizing s with
  | zero => simp [mix_nil]
  | succ k ih =>
    rw [List.replicate_succ, mix_cons, deriv, Fintype.sum_option]
    simp only [activity, Option.elim_none, zero_mul, zero_add, Option.elim_some] at *
    simp_rw [ih]
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_comm (_ + 1 : ℝ),
      mul_assoc, ← pointed_sum, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_left_comm, sum_filter]
    congr 1
    rw [mul_sum]
    exact sum_congr rfl fun t _ => insert_weight M s w t i

open scoped Classical in
def independentMass (M : Matroid I) (w : Vec I) (k : ℕ) :=
  ∑ s ∈ univ.powersetCard k, if M.Indep (↑s : Set I) then ∏ i ∈ s, w i else 0

omit [Fintype I] in
theorem padded (M : Matroid I) (t : Finset I) (m : ℕ) :
    indepTable M (t.val.map some + Multiset.replicate m none) =
      open scoped Classical in
      if M.Indep (↑t : Set I) then (m.factorial : ℝ) else 0 := by
  classical
  have e : (t.val.map some + Multiset.replicate m none).filterMap id = t.val := by
    induction m with
    | zero => simp [Multiset.filterMap_map]
    | succ m ih =>
      rw [Multiset.replicate_succ, Multiset.add_cons,
        Multiset.filterMap_cons_none none _ (f := id) rfl,ih]
  simp [indepTable, Eligible, e, t.nodup]

theorem count_padded (M : Matroid I) (k m : ℕ) (w : Vec I) :
    mix (indepTable M) (List.replicate k (activity w)) (Multiset.replicate m none) =
    (k.factorial : ℝ) * m.factorial * independentMass M w k := by
  classical
  rw [expand_ordered, mul_assoc, independentMass]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro t _
  rw [padded]
  split <;> ring

end LorentzianMatroidExpansion
