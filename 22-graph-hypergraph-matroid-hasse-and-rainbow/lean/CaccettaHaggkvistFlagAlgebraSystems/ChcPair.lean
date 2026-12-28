import CaccettaHaggkvistFlagAlgebraSystems.ChcTangent
import CaccettaHaggkvistFlagAlgebraSystems.ChcFork
import CaccettaHaggkvistFlagAlgebraSystems.ChcTriple

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

variable {V : Type} {A : V → V → Prop} {s : Finset V}

theorem pair_nonneg (ho : Oriented A) (ht : ¬ Triangle A) (hd : Dense num den A s)
    {x y : V} (hy : y ∈ s) :
    0 ≤ ∑ z ∈ s, ∑ w ∈ s, gapTerm (mark A x y) (mark A x z) (mark A x w)
      (mark A y z) (mark A y w) (mark A z w) := by
  by_cases ha : mark A x y = .arrow
  · let t := s.filter fun w => mark A x w = .arrow ∧ mark A y w = .arrow
    let u := s.filter fun w => mark A x w ≠ .back ∧ mark A y w ≠ .back
    have htu : t ⊆ u := by
      intro w hw
      obtain ⟨hw,h1,h2⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨hw, by simp [h1,h2]⟩
    have hsafe : ∀ w ∈ t, localOut A s w ⊆ u := by
      intro w hw v hv
      obtain ⟨_,h1,h2⟩ := Finset.mem_filter.mp hw
      obtain ⟨hv,hwv⟩ := mem_localOut.mp hv
      exact Finset.mem_filter.mpr ⟨hv, avoid_root ho ht (arrow_iff.mp h1) hwv,
        avoid_root ho ht (arrow_iff.mp h2) hwv⟩
    have hbase : localOut A s y ⊆ u := by
      intro v hv
      obtain ⟨hv,hyv⟩ := mem_localOut.mp hv
      exact Finset.mem_filter.mpr ⟨hv, avoid_root ho ht (arrow_iff.mp ha) hyv,
        (back_iff ho).not.mpr (ho hyv)⟩
    have hcap := pair_capacity ho ht hd (show t ⊆ s from Finset.filter_subset _ _) htu hsafe
    simp only [gapTerm, ha, ↓reduceIte, ← Finset.mul_sum]
    apply mul_nonneg (Int.natCast_nonneg _)
    have hgap := mul_le_mul_of_nonneg_left (fork_lower s A x y)
      (mul_nonneg den_pos.le den_pos.le)
    have hcap' := hcap ⟨y,hy,hbase⟩
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
      reserve, Finset.sum_sub_distrib, sum_const_on]
    dsimp [u,t] at hcap'
    linarith only [hcap', hgap]
  · simp [gapTerm,ha]

end Chc
