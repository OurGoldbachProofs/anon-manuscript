import CaccettaHaggkvistFlagAlgebraSystems.ChcScore
import CaccettaHaggkvistFlagAlgebraSystems.ChcDensity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

variable {V : Type} {A : V → V → Prop} {s : Finset V}

/-- Count ordered pairs, including repeated draws. The diagonal only increases
the count relative to twice the number of missing unordered pairs. -/
theorem fork_lower (s : Finset V) (A : V → V → Prop) (x y : V) :
    (gaps A (s.filter fun w => mark A x w = .arrow ∧ mark A y w = .arrow) : ℤ) ≤
      ∑ z ∈ s, ∑ w ∈ s, fork (mark A x z) (mark A x w) (mark A y z) (mark A y w)
        (mark A z w) := by
  classical
  let p := fun w => mark A x w = .arrow ∧ mark A y w = .arrow
  let t := s.filter p
  have h : (gaps A t : ℤ) ≤
      ∑ z ∈ t, ∑ w ∈ t, if mark A z w = .blank then (1 : ℤ) else 0 := by
    unfold gaps
    rw [Nat.cast_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [Finset.sum_boole]
    suffices missing A t z ⊆ t.filter (fun w => mark A z w = .blank) by
      exact_mod_cast Finset.card_le_card this
    intro w hw
    obtain ⟨h1,_,h2,h3⟩ := mem_missing.mp hw
    exact Finset.mem_filter.mpr ⟨h1, blank_iff.mpr ⟨h2,h3⟩⟩
  apply h.trans
  unfold t
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases hz : p z
  · rw [ite_eq_left_iff.mpr (fun hf => (hf hz).elim), Finset.sum_filter]
    refine Finset.sum_le_sum fun w _ => ?_
    simp only [fork, show mark A x z = .arrow ∧ mark A y z = .arrow from hz,
      and_self, true_and, ite_and]
    exact le_rfl
  · split
    · contradiction
    apply Finset.sum_nonneg
    intro w _
    unfold fork
    split <;> decide

end Chc
