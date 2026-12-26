import TwistCompatibility.Genus2.DyadicH.EvenData
import TwistCompatibility.Genus2.DyadicH.OddFacts

noncomputable section
namespace TwistCompatibility.Genus2.DyadicH
open Elliptic.DyadicPadic
open PadicGeneral (centered Separated)
open Family (Admissible)

theorem stable_pair {h d : ℚ_[2]} {z w : Five} (s : Separated h) (hd : d ≠ 0)
    (ha : Admissible (space (centered h) d)) (hz : z ∈ image (centered h) d)
    (hw : w ∈ image (centered h) d) : pairing (mirror z) w = 0 := by
  obtain ⟨v,hv,he⟩ := ha.stable _ ⟨_,hz,rfl⟩
  rw [← mirror_project (trace_zero hz)] at he
  have hu := project_injective (trace_zero hv) (mirror_trace (trace_zero hz)) he
  rw [← hu]
  exact image_orthogonal s.inj hd hv hw

namespace EvenDisk
open OddDisk (unit torsion_factors)
open Module
local notation "𝔽" => ZMod 2
local notation "R" => ZMod 8
variable {h : ℤ_[2]} {d : ℚ_[2]}

theorem outer_mem (ha : (red h).val%2 = 0) (d : ℚ_[2]) :
    outerRow (red h) (cl2 d) ∈ image (centered (h : ℚ_[2])) d := by
  refine Submodule.subset_span (rows_iff.mpr ⟨far (cl2 d),outer_trace _ _ ha,?_⟩)
  have H (a : ℤ_[2]) := entry_value a d
  have h₀ := H (-h)
  have h₁ := H (-1)
  have h₂ := H 0
  have h₃ := H 1
  rw [map_neg] at h₀
  rw [map_neg,map_one] at h₁
  rw [map_zero] at h₂
  rw [map_one] at h₃
  push_cast at h₀ h₁ h₂ h₃
  intro i _
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃
  exact H h

theorem branch_mem (s : Separated (h : ℚ_[2])) (ha : (red h).val%2 = 0)
    (d : ℚ_[2]) (i : Fin 4) :
    branch (red h) (cl2 d) (cl2 h) i ∈ image (centered (h : ℚ_[2])) d := by
  obtain ⟨hl,hr⟩ := (by decide +kernel : ∀ a : R, a.val%2 = 0 →
      (a-1).val%2 = 1 ∧ (1+a).val%2 = 1) _ ha
  have he := cl_unit (a := h-1) (by rw [map_sub,map_one]; exact hl)
  have hf := cl_unit (a := 1+h) (by rw [map_add,map_one]; exact hr)
  rw [map_sub,map_one,PadicInt.coe_sub,PadicInt.coe_one] at he
  rw [map_add,map_one,PadicInt.coe_add,PadicInt.coe_one] at hf
  have ht := torsion_factors s d i
  rw [he,hf] at ht
  exact Submodule.subset_span (rows_iff.mpr ⟨_,ht⟩)

theorem basis_mem (s : Separated (h : ℚ_[2])) (ha : (red h).val%2 = 0)
    (hd : d ≠ 0) (i : Fin 6) :
    basis (red h) (cl2 d) (cl2 h) i ∈ image (centered (h : ℚ_[2])) d := by
  fin_cases i
  · exact branch_mem s ha d 0
  · exact branch_mem s ha d 1
  · exact branch_mem s ha d 2
  · exact branch_mem s ha d 3
  · exact outer_mem ha d
  have ht := mirror_twist s (cl_mul hd s.nz) (outer_mem ha (d*h))
  rw [cl_mul hd s.nz] at ht
  exact ht

theorem exact_image (s : Separated (h : ℚ_[2])) (ha : (red h).val%2 = 0) (hd : d ≠ 0) :
    image (centered (h : ℚ_[2])) d = table (red h) (cl2 d) (cl2 h) := by
  have ht : table (red h) (cl2 d) (cl2 h) ≤ image (centered (h : ℚ_[2])) d := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact basis_mem s ha hd i
  refine (Submodule.eq_of_le_of_finrank_eq ht (le_antisymm (Submodule.finrank_mono ht) ?_)).symm
  rw [table_dimension _ _ _ ha]
  exact rank_at_most_six s.inj hd

theorem dimension (s : Separated (h : ℚ_[2])) (ha : (red h).val%2 = 0) (hd : d ≠ 0) :
    finrank 𝔽 (image (centered (h : ℚ_[2])) d) = 6 := by
  rw [exact_image s ha hd,table_dimension _ _ _ ha]

theorem admissible_iff (s : Separated (h : ℚ_[2])) (he : (red h).val%2 = 0) (hd : d ≠ 0) :
    Admissible (space (centered (h : ℚ_[2])) d) ↔ IsSquare (h : ℚ_[2]) := by
  constructor
  · intro ha
    have ht (i j : Fin 6) : tested (basis (red h) (cl2 d) (cl2 h)) i j = 0 := by
      rw [tested_pair]
      exact stable_pair s hd ha (basis_mem s he hd i) (basis_mem s he hd j)
    exact (square_iff s.nz).mpr (obstruction _ _ _ he (ht 0 1) (ht 0 2) (ht 0 3)
      (ht 0 4) (ht 2 4) (ht 1 3))
  intro hs
  exact ⟨by rw [projection_dimension,dimension s he hd],stable s hs d⟩

end EvenDisk
end TwistCompatibility.Genus2.DyadicH
