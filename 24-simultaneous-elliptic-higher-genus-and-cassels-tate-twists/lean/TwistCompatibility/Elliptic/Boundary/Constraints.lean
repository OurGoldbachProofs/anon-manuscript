import TwistCompatibility.Elliptic.Boundary.Meaning
import TwistCompatibility.Elliptic.Boundary.ProfileCheck
import TwistCompatibility.Elliptic.Boundary.Cover

noncomputable section
namespace TwistCompatibility.Elliptic.Boundary

def validMask (m : ℕ) : Prop :=
  5 ≤ mass m ∧ (mass m = 5 → (m = 103 ∨ m = 118) ∧
    ∀ j : Fin 8, m.testBit j.val = false → 2*(j.val%4)+1 = 1 ∨ 2*(j.val%4)+1 = 7)

theorem small (m : ℕ) (h : m = 103 ∨ m = 118) : validMask m := by
  rcases h with rfl | rfl <;> unfold validMask <;> decide +kernel

theorem bounded_tests : ∀ t ∈ tests, ∀ s ∈ t, ∀ x ∈ s, x < 256 := by decide +kernel

theorem profile_bounded (i : Fin 112) : ∀ s ∈ profile i.val, ∀ x ∈ s, x < 256 := by
  have h := List.all_eq_true.mp profile_test _ (List.mem_map.mpr ⟨i.val,
    List.mem_range.mpr i.isLt,rfl⟩)
  simp only [goodProfile,goodSpace,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  intro s hs
  exact (h.2 _ hs).1.1.2

/-- All eight-bit masks from a family passing the selected tests have
at least five good positions. If there are only five, the normalized
unit residues of all omitted positions are ±1 and every covered
Lagrangian contains the prescribed nonzero vector. -/
theorem constraint (i : Fin 112) (m : ℕ) (hm : m < 256)
    (h : ∀ T ∈ tests, pass (profile i.val) m T) :
    validMask m ∧ (mass m = 5 → ∀ W : Isotropic 4, covers W (profile i.val) m → vec 36 ∈ W.val) := by
  have ht := List.all_eq_true.mp check_all _ (List.mem_map.mpr ⟨i.val,
    List.mem_range.mpr i.isLt,rfl⟩)
  have hc := List.all_eq_true.mp ht m (List.mem_range.mpr hm)
  unfold checkMask at hc
  split at hc
  · unfold validMask
    omega
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at hc
  rcases hc with ⟨hp,h36⟩ | ⟨r,hr,he⟩
  · exact ⟨small _ hp,fun _ => forced_line _ _ (profile_bounded i) h36⟩
  obtain ⟨T,hT,rfl⟩ := List.mem_map.mp hr
  exact False.elim (cannot_reject _ _ _ (profile_bounded i) (bounded_tests T hT) (h T hT) he)

end TwistCompatibility.Elliptic.Boundary
