module
public import InterlacingAndEntropy.EntropyCover
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace InterlacingAndEntropy.Entropy
open Finset Real
open scoped Classical

open Equiv
variable {I : Type} [Fintype I] [DecidableEq I]

def rankOf (p : Perm I) := p.trans (Fintype.equivFin I)

def cost (s : Finset I) (p : Perm I) (i : I) :=
  log (#(s.filter fun j => rankOf p i ≤ rankOf p j))

theorem cost_sum (p : Perm I) (s : Finset I) :
    ∑ i ∈ s, cost s p i = log (Nat.factorial #s) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨a, ha, hm⟩ := exists_min_image s (rankOf p) hs
      have hmin : cost s p a = log #s := by
        rw [cost, filter_true_of_mem hm]
      have hstep (i : I) (hi : i ∈ s.erase a) : cost s p i = cost (s.erase a) p i := by
        have hne : rankOf p i ≠ rankOf p a :=
          (rankOf p).injective.ne (mem_erase.mp hi).1
        have ht := lt_of_le_of_ne (hm i (mem_erase.mp hi).2) hne.symm
        have hh : (s.filter fun j => rankOf p i ≤ rankOf p j) =
            ((s.erase a).filter fun j => rankOf p i ≤ rankOf p j) := by
          ext j
          simp only [mem_filter, mem_erase]
          exact ⟨fun h => ⟨⟨fun he => ht.not_ge (he ▸ h.2), h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
        rw [cost, cost, hh]
      have he : #s = #(s.erase a) + 1 := (card_erase_add_one ha).symm
      rw [← sum_erase_add _ _ ha, hmin, sum_congr rfl hstep, ih _ (erase_ssubset ha), he,
        Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity) (by positivity), add_comm]
    · simp [not_nonempty_iff_eq_empty.mp hs]

theorem cost_symm (s : Finset I) {i j : I} (hi : i ∈ s) (hj : j ∈ s) :
    ∑ p : Perm I, cost s p i = ∑ p : Perm I, cost s p j := by
  apply Fintype.sum_equiv (Equiv.mulRight (swap i j))
  intro p
  let t := swap i j
  have ht : ∀ a, t a ∈ s ↔ a ∈ s := by
    intro a
    by_cases h : a = i
    · simp [t, h, hi, hj]
    by_cases h' : a = j
    · simp [t, h', hi, hj]
    rw [show t a = a from swap_apply_of_ne_of_ne h h']
  have hq (a : I) : rankOf (Equiv.mulRight (swap i j) p) a = rankOf p (t a) := rfl
  have hji : t j = i := swap_apply_right _ _
  unfold cost
  simp only [hq, hji]
  congr 2
  apply card_bij' (fun a _ => t a) (fun a _ => t a)
  · intro a ha
    simp only [mem_filter, ht]
    simpa [t] using ha
  · intro a ha
    exact mem_filter.mpr ⟨(ht a).mpr (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩
  · exact fun a _ => swap_apply_self _ _ _
  · exact fun a _ => swap_apply_self _ _ _

def rowLog (r : ℕ) := log (Nat.factorial r) / r

theorem cost_average (s : Finset I) {i : I} (hi : i ∈ s) :
    ∑ p : Perm I, cost s p i = Fintype.card (Perm I) * rowLog #s := by
  have h : (∑ _j ∈ s, ∑ p : Perm I, cost s p i) =
      ∑ j ∈ s, ∑ p : Perm I, cost s p j :=
    sum_congr rfl fun _ hj => cost_symm s hi hj
  rw [sum_const, nsmul_eq_mul, sum_comm, show (∑ p : Perm I, ∑ j ∈ s, cost s p j) =
    ∑ _p : Perm I, log (Nat.factorial #s) from sum_congr rfl fun p _ => cost_sum p s,
    sum_const, nsmul_eq_mul, card_univ] at h
  have hs : 0 < (#s : ℝ) := by exact_mod_cast card_pos.mpr ⟨i, hi⟩
  rw [rowLog, ← mul_div_assoc, eq_div_iff hs.ne', mul_comm]
  exact h

end InterlacingAndEntropy.Entropy
