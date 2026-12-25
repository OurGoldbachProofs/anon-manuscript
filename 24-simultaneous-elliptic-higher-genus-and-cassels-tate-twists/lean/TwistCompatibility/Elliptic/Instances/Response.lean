import TwistCompatibility.Elliptic.Instances.OddImage

noncomputable section
namespace TwistCompatibility.Elliptic.Descent

open Module Submodule
open Boundary (localSpace Response profile offset)

theorem kernel_parts {m : Model} (hm : m ∈ models) {l : ℕ} (hl : l ∈ labels)
    (z : ℕ) (v : Fin (dim m.curve) → F) :
    v ∈ solutions m.curve l z ↔ localization m.curve v ∈ localSpace (modelCodes m l) ∧
      v ∈ oddKernel m.curve z := by
  rw [solutions_iff hm hl,oddKernel,rows_zero]

/-- Exact dimension formula including any positive-dimensional kernel of
localization on the space cut out by the odd local tests. -/
theorem decomposition {m : Model} (hm : m ∈ models) {l : ℕ} (hl : l ∈ labels) (z : ℕ) :
    finrank F (solutions m.curve l z) = lost m.curve z +
      finrank F ↥(oddImage m.curve z ⊓ localSpace (modelCodes m l)) := by
  have hi : (solutions m.curve l z).map (localization m.curve) =
      oddImage m.curve z ⊓ localSpace (modelCodes m l) := by
    ext w
    constructor
    · rintro ⟨v,hv,rfl⟩
      obtain ⟨hloc,ho⟩ := (kernel_parts hm hl _ _).mp hv
      exact ⟨⟨v,ho,rfl⟩,hloc⟩
    · rintro ⟨⟨v,hv,rfl⟩,h⟩
      exact ⟨v,(kernel_parts hm hl _ _).mpr ⟨h,hv⟩,rfl⟩
  have hk : solutions m.curve l z ⊓ LinearMap.ker (localization m.curve) =
      oddKernel m.curve z ⊓ LinearMap.ker (localization m.curve) := by
    ext v
    rw [mem_inf,mem_inf,kernel_parts hm hl,LinearMap.mem_ker]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨by rw [h.2];exact zero_mem _,h.1⟩,h.2⟩⟩
  rw [← Genus2.restrictedRank (localization m.curve) (solutions m.curve l z),hi,hk,add_comm]
  rfl

theorem model_valid {m : Model} (hm : m ∈ models) : valid m.curve = true := by
  have h := List.mem_map_of_mem (f := Model.curve) hm
  rw [all_models] at h
  exact (List.mem_append.mp h).elim (List.all_eq_true.mp localDimensions _)
    (List.all_eq_true.mp old_dimensions _)

theorem model_index {m : Model} (hm : m ∈ models) :
    m.index < 112 ∧ m.shift < 8 := by
  obtain ⟨hi,hs,_⟩ := matching hm (label_mem 0)
  exact ⟨hi,hs⟩

def response {m : Model} (hm : m ∈ models) :
    Response {z : ℕ // z ∈ choices m.curve} where
  i := ⟨m.index,(model_index hm).1⟩
  t := ⟨m.shift,(model_index hm).2⟩
  defect z := lost m.curve z.val
  boundary z := ⟨oddImage m.curve z.val,lagrangian_image hm z.property⟩

theorem response_score {m : Model} (hm : m ∈ models) (l : Label)
    (z : {z : ℕ // z ∈ choices m.curve}) :
    (response hm).score (offset (response hm).t l) z =
      score m.curve l.val z.val := by
  have hl : l.val ∈ labels := List.mem_range.mpr l.isLt
  have ht : l.val ^^^ m.shift < (profile m.index).length := by
    have he : (profile m.index).length = 8 := Boundary.profile_length ⟨_,(model_index hm).1⟩
    rw [he]
    exact Nat.xor_lt_two_pow (n := 3) l.isLt (model_index hm).2
  rw [score_eq (model_valid hm) hl z.property,decomposition hm hl,modelCodes,
    List.getElem?_eq_getElem ht,Option.getD_some]
  have he : offset (response hm).t l =
      ⟨l.val ^^^ m.shift,Nat.xor_lt_two_pow (n := 3) l.isLt (model_index hm).2⟩ :=
    Fin.ext (Nat.xor_comm _ _)
  rw [he]
  rfl

theorem achievable_iff {m : Model} (hm : m ∈ models) (l : Label) :
    l ∈ (response hm).achievable ↔ possible m.curve l.val := by
  rw [Response.achievable_mem]
  simp only [response_score hm]
  have hl : l.val ∈ labels := List.mem_range.mpr l.isLt
  constructor
  · rintro ⟨z,hz⟩
    rw [score_eq (model_valid hm) hl z.property] at hz
    exact ⟨_,z.property,hz⟩
  · rintro ⟨z,hz,h⟩
    exact ⟨⟨z,hz⟩,by simpa only [score_eq (model_valid hm) hl hz] using h⟩

end TwistCompatibility.Elliptic.Descent
