module

public import StructuralGraphsAndMatroidFlow.ColrKempe

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace StructuralGraphsAndMatroidFlow
open Finset
open scoped Classical

open Relation SimpleGraph

variable {V : Type*} {G H : SimpleGraph V} {d a b : ℕ} {x y z : V} {c : V → V → ℕ}

def Clipped (G H : SimpleGraph V) (x y : V) : Prop :=
  G.Adj x y ∧ ∀ u v, H.Adj u v ↔ G.Adj u v ∧ ¬(u = x ∧ v = y ∨ u = y ∧ v = x)

lemma Clipped.sub (h : Clipped G H x y) : H ≤ G :=
  fun u v huv => ((h.2 u v).mp huv).1

lemma Clipped.spoke (h : Clipped G H x y) {v : V} :
    H.Adj x v ↔ G.Adj x v ∧ v ≠ y := by
  rw [h.2]
  simp [h.1.ne]

lemma Clipped.rim (h : Clipped G H x y) {u v : V}
    (hu : u ≠ x) (hv : v ≠ x) (huv : G.Adj u v) : H.Adj u v :=
  (h.2 _ _).mpr ⟨huv, by simp [hu, hv]⟩

/-- Colors available on the spoke to a neighbor, ignoring its present color. -/
noncomputable def SpokeLists (G H : SimpleGraph V) (x : V) (c : V → V → ℕ)
    (d : ℕ) (v : G.neighborSet x) : Finset ℕ :=
  (range d).filter fun i => ∀ w, H.Adj v.val w → w ≠ x → c v.val w ≠ i

lemma spoke_mem {v : G.neighborSet x} (hi : a < d ∧
    ∀ w, H.Adj v.val w → w ≠ x → c v.val w ≠ a) : a ∈ SpokeLists G H x c d v :=
  mem_filter.mpr ⟨mem_range.mpr hi.1, hi.2⟩

lemma recolor_star (h : Clipped G H x y) (hc : EdgeColors H d c)
    (f : G.neighborSet x → ℕ) (hi : Function.Injective f)
    (hf : ∀ v, f v ∈ SpokeLists G H x c d v) :
    ∃ g, EdgeColors G d g := by
  let g := fun v => if hv : G.Adj x v then f ⟨v, hv⟩ else 0
  have hg : ∀ v (hv : G.Adj x v), g v = f ⟨v, hv⟩ := by
    intro v hv
    exact dite_eq_left hv
  have hl : ∀ v, G.Adj x v → g v < d ∧
      ∀ w, H.Adj v w → w ≠ x → c v w ≠ g v := by
    intro v hv
    rw [hg v hv]
    have hl' := mem_filter.mp (hf ⟨v, hv⟩)
    exact ⟨mem_range.mp hl'.1, hl'.2⟩
  let c' := fun u v => if u = x then g v else if v = x then g u else c u v
  refine ⟨c', ?_, ?_, ?_⟩
  · intro u v huv
    dsimp only [c']
    split_ifs with hu hv
    · exact (huv.ne (hu.trans hv.symm)).elim
    · rfl
    · rfl
    exact hc.1 _ _ (h.rim hu (by assumption) huv)
  · intro u v huv
    dsimp only [c']
    split_ifs with hu hv
    · subst u
      exact (hl v huv).1
    · subst v
      exact (hl u huv.symm).1
    exact hc.2.1 _ _ (h.rim hu hv huv)
  intro u v w huv huw he
  dsimp only [c'] at he
  split_ifs at he with hu hv hw
  · subst u
    rw [hg _ huv, hg _ huw] at he
    exact congrArg Subtype.val (hi he)
  · exact hv.trans hw.symm
  · subst v
    exact ((hl u huv.symm).2 w (h.rim hu hw huw) hw he.symm).elim
  · subst w
    exact ((hl u huw.symm).2 v (h.rim hu hv huv) hv he).elim
  exact hc.2.2 _ _ _ (h.rim hu hv huv) (h.rim hu (by assumption) huw) he

/-- A fan step is legal if the new spoke color is missing at the current tip. -/
def FanStep (H : SimpleGraph V) (c : V → V → ℕ) (x u v : V) : Prop :=
  H.Adj x v ∧ Absent H c u (c x v)

def Fan (H : SimpleGraph V) (c : V → V → ℕ) (x y z : V) : Prop :=
  ReflTransGen (FanStep H c x) y z

/-- Hall's theorem packages all spoke rotations. In a nonextendible coloring a
deficient set must contain the blank and all reachable spokes. -/
lemma fan_forces_spoke [Fintype V] (h : Clipped G H x y) (hc : EdgeColors H d c)
    (bad : ¬∃ g, EdgeColors G d g) (hz : Fan H c x y z) (ha : a < d) (hz' : Absent H c z a) :
    ∃ w, H.Adj x w ∧ c x w = a := by
  let L := SpokeLists G H x c d
  have hd : ¬ ∀ t, (t : Finset (G.neighborSet x)).card ≤ (t.biUnion L).card := by
    intro h'
    obtain ⟨f, hi, hf⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' L).mp h'
    exact bad (recolor_star h hc f hi hf)
  push Not at hd
  obtain ⟨t, ht⟩ := hd
  let y' : G.neighborSet x := ⟨y, h.1⟩
  let f := fun v : G.neighborSet x => c x v.val
  have adj : ∀ v ∈ t.erase y', H.Adj x v.val :=
    fun v hv => h.spoke.mpr ⟨v.property, fun he => (mem_erase.mp hv).1 (Subtype.ext he)⟩
  have sub : (t.erase y').image f ⊆ t.biUnion L := by
    intro i hi
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hi
    refine mem_biUnion.mpr ⟨v, (mem_erase.mp hv).2, spoke_mem
      ⟨(hc.2.1 _ _ (adj v hv)), ?_⟩⟩
    intro w hw hne he
    exact hne (hc.2.2 _ _ _ hw (adj v hv).symm (he.trans (hc.1 _ _ (adj v hv))))
  have sz : ((t.erase y').image f).card = (t.erase y').card := by
    apply card_image_iff.mpr
    exact fun v hv w hw he => Subtype.ext (hc.2.2 _ _ _ (adj v hv) (adj w hw) he)
  have hy : y' ∈ t := by
    by_contra hey
    rw [erase_eq_of_notMem hey] at sub sz
    exact ht.not_ge (sz ▸ card_le_card sub)
  have eq : (t.erase y').image f = t.biUnion L := by
    apply eq_of_subset_of_card_le sub
    rw [sz, card_erase_of_mem hy]
    omega
  have lift : ∀ u : V, (∃ v ∈ t, v.val = u) → ∀ i < d, Absent H c u i →
      ∃ v ∈ t.erase y', c x v.val = i := by
    rintro u ⟨v, hv, rfl⟩ i hi hm
    have hi' : i ∈ t.biUnion L := mem_biUnion.mpr ⟨v, hv, spoke_mem
      ⟨hi, fun w hw _ => hm w hw⟩⟩
    rw [← eq] at hi'
    exact mem_image.mp hi'
  have hreach : ∀ u, Fan H c x y u → ∃ v ∈ t, v.val = u := by
    intro u hu
    induction hu with
    | refl => exact ⟨y', hy, rfl⟩
    | @tail u w _ hstep ih =>
      obtain ⟨v, hv, hv'⟩ := lift u ih (c x w) (hc.2.1 _ _ hstep.1) hstep.2
      exact ⟨v, (mem_erase.mp hv).2, hc.2.2 _ _ _ (adj v hv) hstep.1 hv'⟩
  obtain ⟨v, hv, hv'⟩ := lift z (hreach z hz) a ha hz'
  exact ⟨v, adj v hv, hv'⟩

end StructuralGraphsAndMatroidFlow
