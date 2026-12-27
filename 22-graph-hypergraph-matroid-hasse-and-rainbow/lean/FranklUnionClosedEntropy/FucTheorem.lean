import FranklUnionClosedEntropy.FucFrequency

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace FranklUnionClosedEntropy

noncomputable def C_new : ℝ := 489 / 1250

theorem strict_improvement : C_new > (1531541 : ℝ) / 4000000 := by
  norm_num [C_new]

theorem exact_gain : C_new - 1531541 / 4000000 = 33259 / 4000000 := by
  norm_num [C_new]

theorem frankl_strict {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (hne : F.Nonempty) (htr : F ≠ {∅})
    (hclosed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    ∃ x : α, C_new * (F.card : ℝ) < ((F.filter (fun A => x ∈ A)).card : ℝ) := by
  have hex : ∃ A ∈ F, A.Nonempty := by
    by_contra! h
    apply htr
    obtain ⟨B,hB⟩ := hne
    have hz : ∀ A ∈ F, A = ∅ := h
    ext A
    rw [Finset.mem_singleton]
    exact ⟨hz A, fun ha => (ha.trans (hz B hB).symm).symm ▸ hB⟩
  rw [show C_new = (3912 : ℝ) / 10000 by norm_num [C_new]]
  exact union_closed_frequency_strict F hclosed hex

theorem frankl {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (hne : F.Nonempty) (htr : F ≠ {∅})
    (hclosed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    ∃ x : α, C_new * (F.card : ℝ) ≤ ((F.filter (fun A => x ∈ A)).card : ℝ) := by
  obtain ⟨x,hx⟩ := frankl_strict F hne htr hclosed
  exact ⟨x,hx.le⟩

end FranklUnionClosedEntropy
