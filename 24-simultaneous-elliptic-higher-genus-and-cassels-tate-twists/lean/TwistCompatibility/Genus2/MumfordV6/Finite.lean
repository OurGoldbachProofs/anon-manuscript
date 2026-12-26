import TwistCompatibility.Genus2.MumfordV6.Short

noncomputable section
namespace TwistCompatibility.Genus2.MumfordV6.Quadratic

open Polynomial PadicGeneral PadicGeneral.Mumford Elliptic.Odd PadicGeneral.Sampling
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {r : Fin 5 → ℚ_[p]} {e w : ℚ_[p]} {z : Five}

attribute [local irreducible] short compressedRows

theorem short_witness (hp : p ≠ 2) (hr : Function.Injective r) (he : e ≠ 0)
    {u v : ℚ_[p][X]} (hu : Reduced r e u v) (hs : ¬u.Splits)
    (hn : descent r e u ≠ 0) :
    ∃ q ∈ short r, scalarTest r e q ∧ descent r e u = entry r q := by
  obtain ⟨a,k,hk,rfl⟩ := complete_square hu hs
  have hz := zero_sum hr he hu.1 hu.2.2.2
  rw [abscissa_descent he hk] at hz hn
  obtain ⟨i,_,l,_,hl,hi,_,h'⟩ := anchors _ hz hn
  have hd := distance_ge hp hk (Ne.symm h')
  rw [← norm_pow] at hd
  have hm := depth_le (pow_ne_zero _ (sub_ne_zero.mpr (hr.ne hl.symm))) (center hk) hd
  rw [Padic.valuation_pow] at hm
  have hh : ∃ m ∈ levels r i, 2*m ≤ k.valuation :=
    ⟨_,in_levels r hl.symm,by simpa using hm⟩
  obtain ⟨b,t,ht,h,h_eq,hb,hn'⟩ := shorten hp hr he hk ⟨v,hu⟩ (near_root hp hi) hh
  obtain ⟨s,ha⟩ := match_center (center ht) hb
  obtain ⟨l,_,hw⟩ := digit_error (center ht)
  obtain ⟨hy,hv,he'⟩ := move hp he ht hw ha h
  exact ⟨_,short_mem i s l hn',(test_iff hp he _).mp ⟨hy,hv⟩,h_eq.symm.trans he'⟩

theorem short_valid (hp : p ≠ 2) (he : e ≠ 0) {q : ℚ_[p] × ℚ_[p]} (h : scalarTest r e q) :
    Irreducible (poly q.1 q.2) ∧ (∃ v, Reduced r e (poly q.1 q.2) v) ∧
      descent r e (poly q.1 q.2) = entry r q := by
  have hv := (test_iff hp he q).mpr h
  exact ⟨irreducible hv.1 _,sample_reduced he hv⟩

/-- The entire divisor image is the union of the point span with the
vectors from the tested closed points. The latter need no further span. -/
theorem finite_membership (hp : p ≠ 2) (hr : Function.Injective r) (he : e ≠ 0)
    (hw : ‖w‖ = 1) (hc : cl w = (0,1)) :
    represented r e z ↔
      z ∈ Submodule.span (ZMod 2) (compressedRows r e w : Set Five) ∨
      ∃ q ∈ short r, scalarTest r e q ∧ z = entry r q := by
  rw [← short_span hp hr hw hc]
  constructor
  · rintro ⟨u,v,hu,rfl⟩
    by_cases hs : u.Splits
    · exact .inl (split_mem hr he hu.1 hu.2.2.2 hs)
    by_cases hn : descent r e u = 0
    · exact .inl (hn.symm ▸ Submodule.zero_mem _)
    exact .inr (short_witness hp hr he hu hs hn)
  rintro (hz|⟨q,_,hq,rfl⟩)
  · exact point_span_represented hr he hz
  obtain ⟨_,⟨v,hv⟩,hw'⟩ := short_valid hp he hq
  exact ⟨_,v,hv,hw'.symm⟩

/-- Exact criterion with at most 100 p² quadratic samples, independent of
the spread of root depths, and no dimension or reduction assumptions. -/
theorem finite_iff (hp : p ≠ 2) (hr : Function.Injective r) (he : e ≠ 0)
    (hw : ‖w‖ = 1) (hc : cl w = (0,1)) :
    divisorSpan r e = image r e ↔ ∀ q ∈ short r, scalarTest r e q →
      entry r q ∈ Submodule.span (ZMod 2) (compressedRows r e w : Set Five) := by
  constructor
  · intro h q _ hq
    obtain ⟨_,⟨v,hv⟩,hz⟩ := short_valid hp he hq
    rw [← short_span hp hr hw hc,← h]
    exact (represented_iff hr he).mp ⟨_,v,hv,hz.symm⟩
  intro h
  refine le_antisymm ?_ (image_le hr he)
  intro z hz
  rw [← represented_iff hr he,finite_membership hp hr he hw hc] at hz
  rw [short_span hp hr hw hc]
  rcases hz with ht|⟨q,hq,ha,rfl⟩
  · exact ht
  exact h q hq ha

theorem finite_obstruction (hp : p ≠ 2) (hr : Function.Injective r) (he : e ≠ 0) :
    divisorSpan r e ≠ image r e ↔
      ∃ q ∈ short r, Irreducible (poly q.1 q.2) ∧
        ∃ v, Reduced r e (poly q.1 q.2) v ∧ descent r e (poly q.1 q.2) ∉ image r e := by
  constructor
  · intro h
    obtain ⟨w,hw,hc⟩ := nonsquare_unit (p := p) hp
    rw [Ne,finite_iff hp hr he (unit_norm hw) hc,← short_span hp hr (unit_norm hw) hc] at h
    push Not at h
    obtain ⟨q,hq,hv,hn⟩ := h
    obtain ⟨ht,⟨v,hr'⟩,hz⟩ := short_valid hp he hv
    exact ⟨q,hq,ht,v,hr',hz.symm ▸ hn⟩
  rintro ⟨q,_,_,v,hv,hn⟩ h
  exact hn (h ▸ (represented_iff hr he).mp ⟨_,v,hv,rfl⟩)

end TwistCompatibility.Genus2.MumfordV6.Quadratic
