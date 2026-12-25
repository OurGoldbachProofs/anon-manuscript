import TwistCompatibility.Elliptic.Instances.Response

noncomputable section
namespace TwistCompatibility.Elliptic.Descent

open Module
open Boundary (decode decode_mem)

theorem fold_min_le (xs : List ℕ) (a b : ℕ) :
    xs.foldr min a ≤ b ↔ a ≤ b ∨ ∃ x ∈ xs, x ≤ b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldr_cons,min_le_iff,ih,List.exists_mem_cons_iff]
    tauto

theorem minimum_le {c : Curve} (hc : valid c = true) {l : ℕ} (hl : l ∈ labels) (a : ℕ) :
    minimum c l ≤ a ↔ ∃ z ∈ choices c, finrank F (solutions c l z) ≤ a := by
  rw [minimum,fold_min_le]
  constructor
  · rintro (hh|⟨z,hz,h⟩)
    · have hz : 0 ∈ choices c := List.mem_range.mpr (by positivity)
      exact ⟨_,hz,by rw [← score_eq hc hl hz,score]; exact (Nat.sub_le _ _).trans hh⟩
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
      exact ⟨w,hw,by rwa [← score_eq hc hl hw]⟩
  · rintro ⟨z,hz,h⟩
    exact Or.inr ⟨_,List.mem_map_of_mem hz,by rwa [score_eq hc hl hz]⟩

theorem fold_mask (xs : List ℕ) (P : ℕ → Prop) [DecidablePred P] (i : ℕ)
    (hi : i < xs.length) :
    (xs.foldr (fun l m => (if P l then 1 else 0) + 2*m) 0).testBit i = true ↔ P xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      rw [List.foldr_cons,Nat.testBit_zero,List.getElem_cons_zero]
      by_cases hx : P x <;> simp [hx]
    | succ i =>
      rw [List.foldr_cons,Nat.testBit_succ,List.getElem_cons_succ]
      have he (a : ℕ) : ((if P x then 1 else 0) + 2*a)/2 = a := by split <;> omega
      rw [he]
      exact ih _ _

theorem mask_iff {c : Curve} (hc : valid c = true) (l : Label) :
    (mask c).testBit l.val = true ↔ possible c l.val := by
  have hl : l.val ∈ labels := List.mem_range.mpr l.isLt
  have hi : l.val < labels.length := by simp [labels]
  have he : labels[l.val] = l.val := List.getElem_range hi
  rw [mask,fold_mask labels (fun i => minimum c i ≤ 1) l.val hi]
  simp only [he,minimum_le hc hl]
  rfl

theorem response_mask {m : Model} (hm : m ∈ models) :
    (response hm).achievable = decode (mask m.curve) := by
  ext l
  rw [achievable_iff hm,decode_mem,mask_iff (model_valid hm)]

/-- Read the actual local-matrix criterion as a set of labels. -/
def allowedLabels (c : Curve) : Finset Label := by
  classical
  exact Finset.univ.filter fun l => possible c l.val

theorem allowed_iff (c : Curve) (l : Label) :
    l ∈ allowedLabels c ↔ possible c l.val := by
  classical
  simp [allowedLabels]

theorem exact_masks :
    examples.map allowedLabels = [decode 118,decode 110,decode 219,decode 189] := by
  have h := congrArg (List.map decode) masks
  rw [List.map_map] at h
  refine Eq.trans ?_ h
  apply List.map_congr_left
  intro c hc
  ext l
  exact (allowed_iff _ _).trans ((mask_iff (List.all_eq_true.mp localDimensions _ hc) l).symm.trans
    (decode_mem _ _).symm)

end TwistCompatibility.Elliptic.Descent
