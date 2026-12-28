import CaccettaHaggkvistFlagAlgebraSystems.ChcIndUniqueness
import CaccettaHaggkvistFlagAlgebraSystems.ChcIndPacking

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

namespace Hompe

variable {V : Type} {X Y Z U : Finset V}

theorem cover_three (hx : X ⊆ U) (hy : Y ⊆ U) (hz : Z ⊆ U)
    (hxy : Disjoint X Y) (hxz : Disjoint X Z) (hyz : Disjoint Y Z) :
    X.card + Y.card + Z.card ≤ U.card := by
  classical
  have hc := Finset.card_le_card (Finset.union_subset (Finset.union_subset hx hy) hz)
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hxz,hyz⟩),
    Finset.card_union_of_disjoint hxy] at hc
  exact hc

variable [Fintype V] {A : V → V → Prop} {v s u : V} {a i r : ℕ}

/-- The first shell contains v, its successors and the successors of
the sink in the first region. -/
theorem initial_count (h : ¬ Short A r)
    (hv : ∀ z, (out A v).card ≤ (out A z).card) (hp : 0 < (out A v).card)
    (ha : 1 ≤ a) (hr : 1+2*a ≤ r) (hc : Cap A (region A v 1) a) :
    2 * (out A v).card + (region A v 1).card < Fintype.card V := by
  obtain ⟨s,hs,hsink,hd⟩ := region_sink h hv hp (le_refl _) ha hr hc
  have h1 : v ∉ out A v := fun e => shorten h (single (mem_out.mp e)) (by decide) (by omega)
  have h2 : v ∉ out A s := fun e => (region_gap hs (le_refl _)).2.2 (mem_out.mp e)
  have h3 : v ∉ region A v 1 := fun e => (mem_region.mp e).2.ne rfl
  have h12 : Disjoint (out A v) (out A s) := Finset.disjoint_left.mpr fun y hy hy' =>
    (first_far h (mem_out.mp hy) (by omega : 1+1 ≤ r)) _ (le_refl _) (hd y (mem_out.mp hy'))
  have h13 : Disjoint (out A v) (region A v 1) := Finset.disjoint_left.mpr fun _ hy hy' =>
    (mem_region.mp hy').1 (mem_out.mp hy)
  have h23 : Disjoint (out A s) (region A v 1) := Finset.disjoint_left.mpr fun y hy hy' =>
    hsink y hy' (mem_out.mp hy)
  have hcount := IndTwo.three_blocks h1 h2 h3 h12 h13 h23
  have := hv s
  omega

theorem sink_successors (h : ¬ Short A r) (hr : i+1 ≤ r)
    (hs : s ∈ region A v i) (hd : ∀ c, A s c → Walk A c v i) (hi : 3 ≤ i) :
    out A s ⊆ region A v (i-2) := by
  intro y hy
  have e := mem_out.mp hy
  have nf : ¬ A v y := fun ev => first_far h ev hr _ (le_refl _) (hd y e)
  exact mem_region.mpr ⟨nf,(mem_region.mp hs).2.step e (by omega)⟩

theorem second_successors (h : ¬ Short A r)
    (hv : ∀ z, (out A v).card ≤ (out A z).card) (hp : 0 < (out A v).card)
    (hi : 3 ≤ i) (ha : 1 ≤ a) (hr : i+2*a ≤ r) (hc : Cap A (region A v i) a)
    (hs : s ∈ region A v i) (hsink : ∀ z ∈ region A v i, ¬ A s z) (e : A s u) :
    out A u ⊆ region A v (i-2) ∧ Disjoint (out A u) (region A v i) := by
  have impossible (w : V) (hw : w ∈ region A v i) {j : ℕ} (hj : j ≤ 2) (p : Walk A u w j) :
      False := by
    obtain ⟨l,hl,q⟩ := returns_to_sink h hv hp (by omega) hr hc hs hsink hw
    exact shorten h ((append p q).snoc e) (by omega) (by omega)
  constructor
  · intro y hy
    have ey := mem_out.mp hy
    have hn : ¬ A v y := by
      intro ev
      obtain ⟨w,hw,ew⟩ := escape_layer h ev hv (by omega : i+2 ≤ r)
      exact impossible w hw (le_refl 2) ((single ey).snoc ew)
    have hf := (mem_region.mp hs).2.step e (by omega : i-1 < i)
    exact mem_region.mpr ⟨hn,hf.step ey (by omega)⟩
  · exact Finset.disjoint_left.mpr fun y hy hy' =>
      impossible y hy' (by decide : 1 ≤ 2) (single (mem_out.mp hy))

theorem shell_count (h : ¬ Short A r)
    (hv : ∀ z, (out A v).card ≤ (out A z).card) (hp : 0 < (out A v).card)
    (hi : 3 ≤ i) (ha : 1 ≤ a) (hr : i+2*a ≤ r) (hc : Cap A (region A v i) a)
    (hc' : Cap A (region A v (i-2)) (a+1)) :
    2 * (out A v).card + (region A v i).card ≤ (region A v (i-2)).card := by
  obtain ⟨s,hs,hsink,hd⟩ := region_sink h hv hp (by omega) ha hr hc
  have hxs := sink_successors h (by omega) hs hd hi
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (hp.trans_le (hv s))
  obtain ⟨u,hu,hu',_⟩ := path_sink h (hc'.mono hxs) (by omega) hx
  obtain ⟨hus,huz⟩ := second_successors h hv hp hi ha hr hc hs hsink (mem_out.mp hu)
  have hxy : Disjoint (out A s) (out A u) := IndTwo.sink_disjoint hu'
  have hxz : Disjoint (out A s) (region A v i) := Finset.disjoint_left.mpr fun y hy hy' =>
    hsink y hy' (mem_out.mp hy)
  have hcount := cover_three hxs hus (region_mono (by omega : i-2 ≤ i)) hxy hxz huz
  have h1 := hv s
  have h2 := hv u
  omega

end Hompe

end Chc
