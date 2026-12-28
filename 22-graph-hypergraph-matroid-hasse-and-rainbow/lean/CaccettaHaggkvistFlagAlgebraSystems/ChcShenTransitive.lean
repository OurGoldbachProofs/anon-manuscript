import CaccettaHaggkvistFlagAlgebraSystems.ChcShenTotals

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-! A transitive triple has one source and one sink. Counting the same
triples around the first or the last arc gives the cancellation in Shen's estimate. -/

namespace Shen

variable {V : Type}

theorem rotate_sum (s : Finset V) (f : V → V → V → ℝ) :
    (∑ x ∈ s, ∑ y ∈ s, ∑ z ∈ s, f x y z) =
      ∑ z ∈ s, ∑ x ∈ s, ∑ y ∈ s, f x y z := by
  rw [Finset.sum_comm (f := fun z x => ∑ y ∈ s, f x y z)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

variable [DecidableEq V] (A : V → V → Prop) (s : Finset V)

noncomputable def common (x y : V) : ℝ :=
  (localOut A s x ∩ localOut A s y).card

noncomputable def triples : ℝ := arcSum A s (common A s)

theorem common_sum [DecidableRel A] (x y : V) :
    common A s x y = ∑ z ∈ s, if A x z ∧ A y z then (1 : ℝ) else 0 := by
  have he : localOut A s x ∩ localOut A s y = s.filter (fun z => A x z ∧ A y z) := by
    ext z
    simp only [Finset.mem_inter, mem_localOut, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.1.2, h.2.2⟩, fun h => ⟨⟨h.1,h.2.1⟩, h.1, h.2.2⟩⟩
  rw [common, he, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem common_predecessors (s : Finset V) :
    arcSum A s (common (fun x y => A y x) s) = triples A s := by
  classical
  let R := fun x y => A y x
  have hi : ∀ x y, common R s x y =
      ∑ z ∈ s, if A z x ∧ A z y then (1 : ℝ) else 0 := fun x y => common_sum R s x y
  change arcSum A s (common R s) = _
  simp only [triples, arcSum, hi, common_sum A, localOut, Finset.sum_filter,
    Finset.ite_sum_zero]
  rw [rotate_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun z _ => ?_
  by_cases h₁ : A x y <;> by_cases h₂ : A x z <;> by_cases h₃ : A y z <;>
    simp [h₁, h₂, h₃]

theorem common_internal (s : Finset V) (x y : V) :
    common A s x y = ((localOut A (localOut A s x) y).card : ℝ) := by
  have he : localOut A s x ∩ localOut A s y = localOut A (localOut A s x) y := by
    ext z
    simp only [Finset.mem_inter, mem_localOut]
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1, h.1.1, h.2⟩⟩
  rw [common, he]

end Shen

end Chc
