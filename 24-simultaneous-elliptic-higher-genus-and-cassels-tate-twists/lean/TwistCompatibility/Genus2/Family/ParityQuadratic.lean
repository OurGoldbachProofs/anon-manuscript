import TwistCompatibility.Genus2.Family.ParityQuadraticRows

noncomputable section
namespace TwistCompatibility.Genus2.Curves.CurveH.Comparison

open TwistCompatibility.Genus2.Local.Star (binary_cases)
local notation "𝔹" => ZMod 2

theorem row_orthogonal {w : Place} {l : List ℕ} (h : vanishingRows w l = true) :
    rowSpace (2*w.h) l ≤ (localPolar w).orthogonal (rowSpace (2*w.h) l) := by
  simp only [vanishingRows,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  apply rowSpace_le.mpr
  intro a ha
  apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
  have he : rowSpace (2*w.h) l ≤ LinearMap.ker ((localPolar w).flip (bits _ a)) := by
    apply rowSpace_le.mpr
    intro b hb
    exact (h b hb).2 a ha
  exact fun _ hy => he hy

theorem row_vanishing {w : Place} {l : List ℕ} (h : vanishingRows w l = true) :
    ∀ x ∈ rowSpace (2*w.h) l, quad w x = 0 := by
  have hh := row_orthogonal h
  simp only [vanishingRows,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  have hz : quad w 0 = 0 := by
    have e := local_polarization w 0 0
    rw [zero_add,map_zero,add_zero] at e
    exact add_eq_left.mp e.symm
  intro x hx
  unfold rowSpace at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b,hb,rfl⟩ := hx
    exact (h b hb).1
  | zero => exact hz
  | add x y hx hy ex ey =>
    rw [local_polarization,ex,ey,zero_add,zero_add]
    exact LinearMap.BilinForm.mem_orthogonal_iff.mp (hh hy) _ hx
  | smul r x _ e =>
    rcases binary_cases r with rfl|rfl
    · rw [zero_smul,hz]
    · rw [one_smul,e]

theorem untwisted_quad (w : Place) : ∀ x ∈ untwisted w, quad w x = 0 :=
  row_vanishing (reference_rows w)

theorem local_quad (w : Place) (hw : permitted w) :
    (∃ B : LinearMap.BilinForm 𝔹 (Local w), B.Nondegenerate ∧
      ∀ x y, quad w (x+y) = quad w x + quad w y + B x y) ∧
    (∀ x ∈ fixed w, quad w x = 0) ∧ (∀ x ∈ allowed w, quad w x = 0) :=
  ⟨⟨localPolar w,polar_nondegenerate w,local_polarization w⟩,
   row_vanishing (fixed_rows w),row_vanishing (allowed_rows w hw)⟩

end TwistCompatibility.Genus2.Curves.CurveH.Comparison
