module
public import InterlacingAndEntropy.EntropyPermanent
public import InterlacingAndEntropy.EntropyTight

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
variable {I : Type} [Fintype I] [DecidableEq I] (A : I → Finset I)

theorem last_pair {i j : I} (hne : i ≠ j) :
    ∃ p : Perm I, ∀ a, a ∈ earlier p i ↔ a ≠ i ∧ a ≠ j := by
  obtain ⟨u, _, hu⟩ := exists_max_image univ (Fintype.equivFin I) ⟨i, mem_univ _⟩
  let q := swap j u
  have hq (a : I) : rankOf q a ≤ rankOf q j := by
    change Fintype.equivFin I (q a) ≤ Fintype.equivFin I (swap j u j)
    rw [swap_apply_left]
    exact hu _ (mem_univ _)
  obtain ⟨v, hv, hm⟩ := exists_max_image (univ.erase j) (rankOf q)
    ⟨i, mem_erase.mpr ⟨hne, mem_univ _⟩⟩
  have hvj : j ≠ v := (mem_erase.mp hv).1.symm
  let p := q * swap i v
  have hp (a : I) : rankOf p a = rankOf q (swap i v a) := rfl
  have hi : rankOf p i = rankOf q v := by rw [hp, swap_apply_left]
  refine ⟨p, fun a => ?_⟩
  simp only [earlier, mem_filter, mem_univ, true_and]
  refine ⟨fun h => ⟨fun he => h.ne (congrArg (rankOf p) he), ?_⟩, fun h => ?_⟩
  · intro he
    rw [he, hi, hp, swap_apply_of_ne_of_ne hne.symm hvj] at h
    exact h.not_ge (hq _)
  · apply lt_of_le_of_ne _ ((rankOf p).injective.ne h.1)
    rw [hi, hp]
    apply hm
    rw [mem_erase, ne_eq, swap_apply_eq_iff, swap_apply_of_ne_of_ne hne.symm hvj]
    exact ⟨h.2, mem_univ _⟩

def tight (P : Law (matchings A)) := ∀ p i, contribution A P p i = budget A P p i

/-- All rows except two can be inspected first. Every allowed last swap must work. -/
theorem reciprocal (P : Law (matchings A)) (ht : tight A P)
    (w : matchings A) (i j : I) (h : w.val j ∈ A i) :
    w.val i ∈ A j := by
  by_cases he : i = j
  · exact he ▸ allowed A w i
  obtain ⟨p, hp⟩ := last_pair he
  have hc : w.val j ∈ choices A p i (history A p i w) :=
    mem_filter.mpr ⟨h, fun a h' => ((hp a).mp a.prop).2 (w.val.injective h')⟩
  obtain ⟨v, hv, hv'⟩ := full_choices P (history A p i) (fun u => u.val i)
    (choices A p i) (permitted A p i) (ht p i) w hc
  obtain ⟨k, hk⟩ := v.val.surjective (w.val i)
  have hki : k ≠ i := by
    intro he'
    rw [he'] at hk
    exact he (w.val.injective (hk.symm.trans hv'))
  by_cases hkj : k = j
  · rw [← hk, ← hkj]
    exact allowed A v k
  have eq : v.val k = w.val k := congrFun hv ⟨k, (hp k).mpr ⟨hki, hkj⟩⟩
  exact False.elim (hki (w.val.injective (eq.symm.trans hk)))

theorem row_subset (P : Law (matchings A)) (ht : tight A P)
    (w : matchings A) (i j : I) (h : w.val j ∈ A i) : A i ⊆ A j := by
  intro x hx
  obtain ⟨k, rfl⟩ := w.val.surjective x
  by_cases hji : j = i
  · exact hji.symm ▸ hx
  by_cases hjk : j = k
  · exact hjk ▸ allowed A w j
  have hm : w.val * swap i k ∈ matchings A := by
    apply mem_filter.mpr
    refine ⟨mem_univ _, fun a => ?_⟩
    rw [Perm.mul_apply]
    by_cases ha : a = i
    · rw [ha, swap_apply_left]
      exact hx
    by_cases hb : a = k
    · rw [hb, swap_apply_right]
      exact reciprocal A P ht w i k hx
    rw [swap_apply_of_ne_of_ne ha hb]
    exact allowed A w _
  have hh := reciprocal A P ht ⟨_, hm⟩ i j
  simp only [Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne hji hjk] at hh
  exact hh h

/-- Permuting columns by σ makes the support the equivalence relation of equal rows. -/
def blocks : Prop :=
  ∃ σ : Perm I, ∀ i j, σ j ∈ A i ↔ A i = A j

theorem blocks_of_tight (P : Law (matchings A)) (ht : tight A P)
    (w : matchings A) : blocks A := by
  refine ⟨w.val, fun i j => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact Subset.antisymm (row_subset A P ht w i j h)
      (row_subset A P ht w j i (reciprocal A P ht w i j h))
  · rw [h]
    exact allowed A w j

end InterlacingAndEntropy.Entropy
