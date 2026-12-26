import TwistCompatibility.Genus2.MumfordV6.Samples

noncomputable section
namespace TwistCompatibility.Genus2.MumfordV6.Quadratic

open Polynomial PadicGeneral PadicGeneral.Mumford Elliptic.Odd PadicGeneral.Sampling Module
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {r : Fin 5 → ℚ_[p]} {e k w : ℚ_[p]} {z : Five}

attribute [local irreducible] samples compressedRows

theorem irreducible (hk : ¬IsSquare k) (a : ℚ_[p]) : Irreducible (poly a k) := by
  obtain ⟨hm,hn⟩ := poly_degree a k
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three hn.ge (by omega)]
  by_contra h
  obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero h
  rw [mem_roots hm.ne_zero,IsRoot.def,poly,eval_sub,eval_pow,eval_sub,eval_X,eval_C,eval_C,
    sub_eq_zero] at hx
  exact hk (hx ▸ IsSquare.sq _)

def extra (r : Fin 5 → ℚ_[p]) (e : ℚ_[p]) : Finset Five :=
  ((samples r).filter (valid r e)).image (entry r)

/-- Membership, without any lower bound on the dimension of the point span.
A single closed quadratic point always suffices for a class outside it. -/
theorem represented_iff_samples (hp : p ≠ 2) (hr : Function.Injective r) (he : e ≠ 0) :
    represented r e z ↔ z ∈ image r e ∨ z ∈ extra r e := by
  constructor
  · rintro ⟨u,v,hu,rfl⟩
    by_cases hs : u.Splits
    · exact .inl (split_mem hr he hu.1 hu.2.2.2 hs)
    by_cases hn : descent r e u = 0
    · exact .inl (hn.symm ▸ Submodule.zero_mem _)
    obtain ⟨q,hq,hv,hw⟩ := find_sample hp hr he hu hs hn
    exact .inr (Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr ⟨hq,hv⟩,hw.symm⟩)
  rintro (hz|hz)
  · exact point_span_represented hr he hz
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨⟨v,hv⟩,hw⟩ := sample_reduced he (Finset.mem_filter.mp hq).2
  exact ⟨_,v,hv,hw.symm⟩

theorem image_formula (hp : p ≠ 2) (hr : Function.Injective r) (he : e ≠ 0)
    (hw : ‖w‖ = 1) (hc : cl w = (0,1)) :
    (divisorSpan r e : Set Five) =
      (Submodule.span (ZMod 2) (compressedRows r e w : Set Five) : Set Five) ∪
      (extra r e : Set Five) := by
  ext x
  rw [← short_span hp hr hw hc]
  exact (represented_iff hr he).symm.trans (represented_iff_samples hp hr he)

/-- A finite iff for every split quintic, including all singular projections.
Each side uses only root differences, finite residue digits and square tests. -/
theorem equal_iff (hp : p ≠ 2) (hr : Function.Injective r) (he : e ≠ 0)
    (hw : ‖w‖ = 1) (hc : cl w = (0,1)) :
    divisorSpan r e = image r e ↔ ∀ q ∈ samples r, valid r e q →
      entry r q ∈ Submodule.span (ZMod 2) (compressedRows r e w : Set Five) := by
  rw [← short_span hp hr hw hc]
  constructor
  · intro h q _ hq
    obtain ⟨⟨v,hv⟩,hz⟩ := sample_reduced he hq
    rw [← h]
    exact (represented_iff hr he).mp ⟨_,v,hv,hz.symm⟩
  intro h
  refine le_antisymm ?_ (image_le hr he)
  intro z hz
  rcases (represented_iff_samples hp hr he).mp ((represented_iff hr he).mpr hz) with ht|ht
  · exact ht
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hq
  exact h q ha hb

theorem obstruction_iff (hp : p ≠ 2) (hr : Function.Injective r) (he : e ≠ 0) :
    divisorSpan r e ≠ image r e ↔
      ∃ q ∈ samples r, Irreducible (poly q.1 q.2) ∧
        ∃ v, Reduced r e (poly q.1 q.2) v ∧ descent r e (poly q.1 q.2) ∉ image r e := by
  constructor
  · intro h
    obtain ⟨w,hw,hc⟩ := nonsquare_unit (p := p) hp
    rw [Ne,equal_iff hp hr he (unit_norm hw) hc,← short_span hp hr (unit_norm hw) hc] at h
    push Not at h
    obtain ⟨q,hq,hv,hn⟩ := h
    obtain ⟨⟨v,hr'⟩,hz⟩ := sample_reduced he hv
    exact ⟨q,hq,irreducible hv.1 _,v,hr',hz.symm ▸ hn⟩
  rintro ⟨q,_,_,v,hv,hn⟩ h
  exact hn (h ▸ (represented_iff hr he).mp ⟨_,v,hv,rfl⟩)

def missing (r : Fin 5 → ℚ_[p]) (e : ℚ_[p]) : Set Five :=
  (extra r e : Set Five) \ (image r e : Set Five)

theorem missing_card (hp : p ≠ 2) (hr : Function.Injective r) (he : e ≠ 0) :
    (missing r e).ncard =
      2^finrank (ZMod 2) (divisorSpan r e) - 2^finrank (ZMod 2) (image r e) := by
  have hf : missing r e = (divisorSpan r e : Set Five) \ (image r e : Set Five) := by
    ext x
    have hh : x ∈ divisorSpan r e ↔ x ∈ image r e ∨ x ∈ extra r e :=
      (represented_iff hr he).symm.trans (represented_iff_samples hp hr he)
    simp only [missing,Set.mem_sdiff,SetLike.mem_coe,hh]
    tauto
  have hc (S : Submodule (ZMod 2) Five) :
      (S : Set Five).ncard = 2^finrank (ZMod 2) S := by
    rw [← Nat.card_coe_set_eq]
    change Nat.card S = _
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_eq_fintype_card (α := ZMod 2),ZMod.card]
  rw [hf,Set.ncard_sdiff (show (image r e : Set Five) ⊆ (divisorSpan r e : Set Five) from image_le hr he),
    hc,hc]

/-- The exact possible sizes of the finite difference for the two small
ranks are conditional. This does not assert that either rank occurs. -/
theorem low_ranks (hp : p ≠ 2) (hr : Function.Injective r) (he : e ≠ 0)
    (hne : divisorSpan r e ≠ image r e) :
    (finrank (ZMod 2) (image r e) = 3 → (missing r e).ncard = 8) ∧
    (finrank (ZMod 2) (image r e) = 2 → (missing r e).ncard = 4 ∨ (missing r e).ncard = 12) := by
  have hl := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (image_le hr he) (Ne.symm hne))
  have ht := rank_at_most_four hp hr he
  rw [missing_card hp hr he]
  constructor
  · intro h
    rw [h,show finrank (ZMod 2) (divisorSpan r e) = 4 by omega]
    decide
  intro h
  rcases (show finrank (ZMod 2) (divisorSpan r e) = 3 ∨ finrank (ZMod 2) (divisorSpan r e) = 4 by omega)
    with hh|hh <;> rw [h,hh] <;> decide

end TwistCompatibility.Genus2.MumfordV6.Quadratic
