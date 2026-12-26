import GraphMatroidUltimateCore.SixSupport

/-!
The cycle test on arbitrary coordinate words. Each coordinate missing from a
word occurs in three residual edges, contradicting the valency condition.
-/

namespace GraphMatroidUltimate

open Equiv Finset

def sixFree (u : Fin 6) : Finset (Fin 6) :=
  univ.filter fun i => u ∉ ({i, i + 1, i + 2} : Finset (Fin 6))

def sixIncidence (s : Fin 6 → Fin 6) (u : Fin 6) : Finset (Fin 6) :=
  univ.filter fun i => u ∈ sixResidual s i

theorem sixFree_card : ∀ u, (sixFree u).card = 3 := by decide +kernel

theorem sixIncidence_mem (s : Fin 6 → Fin 6) (u i : Fin 6) :
    i ∈ sixIncidence s u ↔ s i ≠ u ∧ i ∈ sixFree u := by
  simp only [sixIncidence, sixFree, sixResidual, mem_filter, mem_sdiff, mem_univ, true_and,
    mem_insert, mem_singleton, not_or]
  exact ⟨fun h => ⟨Ne.symm h.2.2.2, h.1, h.2.1, h.2.2.1⟩,
    fun h => ⟨h.2.1, h.2.2.1, h.2.2.2, Ne.symm h.1⟩⟩

theorem sixValency_of_perm (s : Perm (Fin 6)) (h : sixAllowed s) (u : Fin 6) :
    (sixIncidence s u).card = 2 := by
  have he : sixIncidence s u = (sixFree u).erase (s.symm u) := by
    ext i
    rw [sixIncidence_mem, mem_erase, Ne, Ne, Equiv.eq_symm_apply]
  have hm : s.symm u ∈ sixFree u := by
    have hr := h (s.symm u)
    rw [Equiv.apply_symm_apply] at hr
    simpa only [sixFree, mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
      not_or] using hr
  rw [he, card_erase_of_mem hm, sixFree_card]

theorem sixPerm_of_valency (s : Fin 6 → Fin 6) (h : ∀ u, (sixIncidence s u).card = 2) :
    Function.Bijective s := by
  apply Finite.surjective_iff_bijective.mp
  intro u
  by_contra hu
  have he : sixIncidence s u = sixFree u := by
    ext i
    rw [sixIncidence_mem, and_iff_right (show s i ≠ u from fun e => hu ⟨i, e⟩)]
  have hf := h u
  rw [he, sixFree_card] at hf
  exact (by decide : (3 : ℕ) ≠ 2) hf

def sixWords : Finset (Fin 6 → Fin 6) :=
  univ.filter fun s : Fin 6 → Fin 6 =>
    sixAllowed s ∧ sixConnected s ∧ ∀ u, (sixIncidence s u).card = 2

variable {R : Type*} [CommRing R]

def sixCycleSum (B : Matrix (Fin 6) (Fin 6) R) : R :=
  ∑ s ∈ sixWords, ∏ i, B (s i) i

theorem sixHamilton_cycle (B : Matrix (Fin 6) (Fin 6) R) :
    sixHamilton B = sixCycleSum B := by
  rw [sixHamilton, ← sixSupport_eq, sixCycleSum]
  refine sum_bij (fun s _ => ⇑s) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro s hs
    obtain ⟨ha, hc⟩ := (mem_filter.mp hs).2
    exact mem_filter.mpr ⟨mem_univ _, ha, hc, sixValency_of_perm s ha⟩
  · intro s _ t _ h
    exact Perm.ext (congrFun h)
  · intro s hs
    obtain ⟨ha, hc, hv⟩ := (mem_filter.mp hs).2
    exact ⟨Equiv.ofBijective s (sixPerm_of_valency s hv), mem_filter.mpr ⟨mem_univ _, ha, hc⟩, rfl⟩

variable [CharP R 2]

theorem sixCycle216 (B : Matrix (Fin 6) (Fin 6) R) :
    ∑ t ∈ sixChoices sixLong, sixCycleSum (sixMove B t) = B.det := by
  simp_rw [← sixHamilton_cycle]
  exact (sixIdentity216 B).2

theorem sixCycle144 (B : Matrix (Fin 6) (Fin 6) R) :
    ∑ t ∈ sixChoices sixShort, sixCycleSum (sixMove B t) = B.det := by
  simp_rw [← sixHamilton_cycle]
  exact (sixIdentity144 B).2

end GraphMatroidUltimate
