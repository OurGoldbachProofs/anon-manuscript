import CaccettaHaggkvistFlagAlgebraSystems.ChcIndLayers

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

namespace Hompe

variable {V : Type} [Fintype V] {A : V → V → Prop} {v s : V} {a i r : ℕ}

/-- A sink of the far region has all its out-neighbours at distance i
from the base vertex. -/
theorem sink_distance (h : ¬ Short A r)
    (hv : ∀ z, (out A v).card ≤ (out A z).card)
    (hi : 1 ≤ i) (hr : i+2*a ≤ r) (hc : Cap A (region A v i) a)
    (hs : s ∈ region A v i) (hsink : ∀ z ∈ region A v i, ¬ A s z) :
    ∀ c, A s c → Walk A c v i := by
  classical
  intro b e
  by_cases eb : A v b
  · have ha := hc.pos hs
    obtain ⟨w,hw,ew⟩ := escape_layer h eb hv (by omega : i+2 ≤ r)
    let H := (region A v i).filter (CSS.gap A s)
    have hH : Cap A H (a-1) :=
      hc.drop (Finset.filter_subset _ _) hs fun _ hy => (Finset.mem_filter.mp hy).2
    have hne : w ≠ s := fun he =>
      shorten h ((single e).snoc (show A b s from he ▸ ew)) (by decide) (by omega)
    have hnw : ¬ A w s := fun e' =>
      shorten h (((single e).snoc ew).snoc e') (by decide) (by omega)
    have hwH : w ∈ H := Finset.mem_filter.mpr ⟨hw,hne,hsink w hw,hnw⟩
    obtain ⟨u,hu,huH,l,hl,p⟩ := path_sink h hH (by omega) hwH
    obtain ⟨hui,hgu⟩ := Finset.mem_filter.mp hu
    have hub : ¬ A u b := fun e' =>
      shorten h ((p.snoc e').snoc ew) (by omega) (by omega)
    have huS : ∀ z ∈ region A v i, ¬ A u z := by
      intro z hz ez
      have hzs : z ≠ s := fun he => hgu.2.2 (he ▸ ez)
      have hsz : ¬ A s z := hsink z hz
      have hzs' : ¬ A z s := fun e' =>
        shorten h ((((p.snoc ez).snoc e').snoc e).snoc ew) (by omega) (by omega)
      exact huH z (Finset.mem_filter.mpr ⟨hz,hzs,hsz,hzs'⟩) ez
    obtain ⟨c,ec,hnc⟩ := avoid_set hv eb hub
    have q := sink_step hui huS ec hnc
    exact (shorten h (((append (p.snoc ec) q).snoc eb).snoc ew) (by omega) (by omega)).elim
  · exact sink_step hs hsink e eb


/-- Every later region is nonadjacent to the current sink. -/
theorem avoid_sink
    (hd : ∀ c, A s c → Walk A c v i) (hsink : ∀ z ∈ region A v i, ¬ A s z)
    (hp : 0 < (out A s).card) {j : ℕ} (hj : i+2 ≤ j) :
    ∀ y ∈ region A v j, CSS.gap A s y := by
  obtain ⟨c,hc⟩ := Finset.card_pos.mp hp
  have e := mem_out.mp hc
  have p := append (single e) (hd c e)
  intro y hy
  have hf := (mem_region.mp hy).2
  exact ⟨fun eq => hf _ (by omega) (eq.symm ▸ p),
    hsink y (region_mono (by omega : i ≤ j) hy),
    fun e' => hf _ (by omega) (append (single e') p)⟩

end Hompe

end Chc
