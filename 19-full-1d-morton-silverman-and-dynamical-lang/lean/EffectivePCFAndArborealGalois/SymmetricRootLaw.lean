import Mathlib
import EffectivePCFAndArborealGalois.BranchingLaws

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectivePCFAndArborealGalois.SymmetricRootLaw

export EffectivePCFAndArborealGalois.BranchingLaws (tail symmetric)

variable {d : ℕ}

theorem fixed_count (s : Finset (Fin d)) :
    Fintype.card {g : Equiv.Perm (Fin d) // ∀ i ∈ s, g i = i} =
      (d - s.card).factorial := by
  let f : Equiv.Perm {i : Fin d // i ∉ s} →
      {g : Equiv.Perm (Fin d) // ∀ i ∈ s, g i = i} :=
    fun g => ⟨Equiv.Perm.ofSubtype g, fun _ hi =>
      Equiv.Perm.ofSubtype_apply_of_not_mem g (not_not.mpr hi)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro g h he
      apply Equiv.Perm.ofSubtype_injective
      exact congrArg Subtype.val he
    · rintro ⟨g,hg⟩
      have he (i : Fin d) : g i ∉ s ↔ i ∉ s := by
        apply not_congr
        constructor
        · intro hi
          have eq := g.injective (hg _ hi)
          rwa [eq] at hi
        · intro hi; rwa [hg _ hi]
      refine ⟨g.subtypePerm (p := fun i => i ∉ s) he, Subtype.ext ?_⟩
      exact Equiv.Perm.ofSubtype_subtypePerm he (fun i h hi => h (hg i hi))
  rw [← Fintype.card_congr (Equiv.ofBijective _ hf), Fintype.card_perm,
    Fintype.card_subtype_compl]
  simp

theorem expand (g : Equiv.Perm (Fin d)) (x : ℝ) :
    (∏ i, if g i = i then 1-x else 1) =
    ∑ s ∈ (Finset.univ : Finset (Fin d)).powerset,
      if ∀ i ∈ s, g i = i then (-x)^s.card else 0 := by
  have e (i : Fin d) : (if g i = i then 1-x else 1) =
      (if g i = i then -x else 0) + 1 := by split <;> ring
  simp_rw [e]
  rw [Finset.prod_add]
  simp [Finset.prod_ite_zero]

theorem total (d : ℕ) (x : ℝ) :
    (∑ g : Equiv.Perm (Fin d), ∏ i, if g i = i then 1-x else 1) =
    d.factorial * ∑ k ∈ Finset.range (d+1), (-x)^k / (k.factorial:ℝ) := by
  classical
  simp_rw [expand]
  rw [Finset.sum_comm]
  have e (s : Finset (Fin d)) :
      (∑ g : Equiv.Perm (Fin d), if ∀ i ∈ s, g i = i then (-x)^s.card else 0) =
        ((d-s.card).factorial:ℝ) * (-x)^s.card := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype,
      fixed_count]
  simp_rw [e]
  rw [Finset.sum_powerset, Finset.card_univ, Fintype.card_fin, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.sum_powersetCard k _ (fun n => ((d-n).factorial:ℝ) * (-x)^n), nsmul_eq_mul,
    Finset.card_univ, Fintype.card_fin]
  have hl : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have he : (d.choose k:ℝ) * k.factorial * (d-k).factorial = d.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hl
  have hp : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [← he]
  field_simp

theorem factorial_sum (d j : ℕ) (x : ℝ) :
    1 - tail d j x =
      ∑ k ∈ Finset.range (d+1), (-x)^k * j.factorial / ((j+k).factorial:ℝ) := by
  induction d generalizing j with
  | zero => simp [tail, (Nat.factorial_pos j).ne']
  | succ d ih =>
    rw [tail, Finset.sum_range_succ', ih]
    simp only [pow_zero, Nat.add_zero, one_mul]
    have h0 : (0:ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
    rw [div_self h0.ne', sub_eq_neg_add, ← neg_mul, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ,
      show j+1+k = j+(k+1) by omega]
    field_simp

theorem root_average (d : ℕ) (x : ℝ) :
    1 - (∑ g : Equiv.Perm (Fin d), ∏ i, if g i = i then 1-x else 1) /
      Fintype.card (Equiv.Perm (Fin d)) = symmetric d x := by
  rw [total, Fintype.card_perm, Fintype.card_fin, mul_div_cancel_left₀ _
    (by exact_mod_cast (Nat.factorial_pos d).ne')]
  have he := factorial_sum d 0 x
  simp only [Nat.zero_add, Nat.factorial_zero, Nat.cast_one, mul_one] at he
  rw [← he, symmetric]
  ring

end EffectivePCFAndArborealGalois.SymmetricRootLaw

#print axioms EffectivePCFAndArborealGalois.SymmetricRootLaw.fixed_count
#print axioms EffectivePCFAndArborealGalois.SymmetricRootLaw.expand
#print axioms EffectivePCFAndArborealGalois.SymmetricRootLaw.total
#print axioms EffectivePCFAndArborealGalois.SymmetricRootLaw.factorial_sum
#print axioms EffectivePCFAndArborealGalois.SymmetricRootLaw.root_average
