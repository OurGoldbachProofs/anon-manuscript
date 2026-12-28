import CaccettaHaggkvistFlagAlgebraSystems.ChcIndLayerSink

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

namespace Hompe

variable {V : Type} [Fintype V] {A : V → V → Prop} {v s : V} {a i r : ℕ}

theorem region_nonempty (h : ¬ Short A r)
    (hv : ∀ z, (out A v).card ≤ (out A z).card) (hp : 0 < (out A v).card)
    (hr : i+2 ≤ r) : (region A v i).Nonempty := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hp
  obtain ⟨w,hw,_⟩ := escape_layer h (mem_out.mp hx) hv hr
  exact ⟨w,hw⟩

theorem region_sink (h : ¬ Short A r)
    (hv : ∀ z, (out A v).card ≤ (out A z).card) (hp : 0 < (out A v).card)
    (hi : 1 ≤ i) (ha : 1 ≤ a) (hr : i+2*a ≤ r) (hc : Cap A (region A v i) a) :
    ∃ s ∈ region A v i, (∀ z ∈ region A v i, ¬ A s z) ∧ ∀ c, A s c → Walk A c v i := by
  obtain ⟨x,hx⟩ := region_nonempty h hv hp (by omega : i+2 ≤ r)
  obtain ⟨s,hs,hsink,_⟩ := path_sink h hc (by omega) hx
  exact ⟨s,hs,hsink,sink_distance h hv hi hr hc hs hsink⟩

theorem next_cap (h : ¬ Short A r)
    (hv : ∀ z, (out A v).card ≤ (out A z).card) (hp : 0 < (out A v).card)
    (hi : 1 ≤ i) (ha : 1 ≤ a) (hr : i+2*a ≤ r) (hc : Cap A (region A v i) a) :
    Cap A (region A v (i+2)) (a-1) := by
  obtain ⟨s,hs,hsink,hd⟩ := region_sink h hv hp hi ha hr hc
  exact hc.drop (region_mono (by omega)) hs
    (avoid_sink hd hsink (hp.trans_le (hv s)) (le_refl _))

/-- There are at least a pairwise nonadjacent vertices in the region.
The contrapositive formulation avoids choosing an ordering of them. -/
theorem cap_tight (h : ¬ Short A r)
    (hv : ∀ z, (out A v).card ≤ (out A z).card) (hp : 0 < (out A v).card)
    (hi : 1 ≤ i) (ha : 1 ≤ a) (hr : i+2*a ≤ r) :
    ¬ Cap A (region A v i) (a-1) := by
  induction a generalizing i with
  | zero => omega
  | succ a ih =>
    intro hc
    by_cases hz : a = 0
    · obtain ⟨x,hx⟩ := region_nonempty h hv hp (by omega : i+2 ≤ r)
      have := hc.pos hx
      omega
    have hc' : Cap A (region A v i) a := hc
    exact ih (i := i+2) (by omega) (by omega) (by omega)
      (next_cap h hv hp hi (by omega : 1 ≤ a) (by omega) hc')

theorem sink_unique (h : ¬ Short A r)
    (hv : ∀ z, (out A v).card ≤ (out A z).card) (hp : 0 < (out A v).card)
    (hi : 1 ≤ i) (hr : i+2*a ≤ r) (hc : Cap A (region A v i) a)
    (hs : s ∈ region A v i) (hsink : ∀ z ∈ region A v i, ¬ A s z)
    {t : V} (ht : t ∈ region A v i) (htsink : ∀ z ∈ region A v i, ¬ A t z) :
    t = s := by
  classical
  by_contra hne
  have ha := hc.pos hs
  let T := (region A v i).filter (CSS.gap A s)
  have hT : Cap A T (a-1) :=
    hc.drop (Finset.filter_subset _ _) hs fun _ hy => (Finset.mem_filter.mp hy).2
  have htT : t ∈ T := Finset.mem_filter.mpr ⟨ht,hne,hsink t ht,htsink s hs⟩
  have hpos := hT.pos htT
  have hs' := sink_distance h hv hi hr hc hs hsink
  have ht' := sink_distance h hv hi hr hc ht htsink
  have hnext : region A v (i+2) ⊆ T := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨region_mono (by omega : i ≤ i+2) hx,
      avoid_sink hs' hsink (hp.trans_le (hv s)) (le_refl _) x hx⟩
  exact cap_tight h hv hp (i := i+2) (by omega) hpos (by omega)
    (hT.drop hnext htT (avoid_sink ht' htsink (hp.trans_le (hv t)) (le_refl _)))

theorem returns_to_sink (h : ¬ Short A r)
    (hv : ∀ z, (out A v).card ≤ (out A z).card) (hp : 0 < (out A v).card)
    (hi : 1 ≤ i) (hr : i+2*a ≤ r) (hc : Cap A (region A v i) a)
    (hs : s ∈ region A v i) (hsink : ∀ z ∈ region A v i, ¬ A s z)
    {w : V} (hw : w ∈ region A v i) : ∃ l, l < 2*a ∧ Walk A w s l := by
  obtain ⟨t,ht,htsink,p⟩ := path_sink h hc (by omega) hw
  exact sink_unique h hv hp hi hr hc hs hsink ht htsink ▸ p

end Hompe

end Chc
