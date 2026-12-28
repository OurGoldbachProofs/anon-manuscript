import ErdosHajnalBlockadesAndSixVertexSystems.EhbCGraph

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {U V : Type}

instance graphDecidable (n x : ℕ) : DecidableRel (graph n x).Adj :=
  fun i j => inferInstanceAs (Decidable (link x i j = true))

/-- Three pairwise distinct, mutually nonadjacent vertices.
The first position is distinguished. -/
def Safe (H : SimpleGraph U) (a b c : U) : Prop :=
  Hᶜ.Adj a b ∧ Hᶜ.Adj a c ∧ Hᶜ.Adj b c

/-- Slide the marked token or either companion until the marked token is
the middle vertex of an induced five-vertex path with the other two at its ends. -/
inductive ReachMiddle (H : SimpleGraph U) : U → U → U → Prop
  | middle {a b c : U} (u v : U) (bu : Hᶜ.Adj b u) (cv : Hᶜ.Adj c v)
      (vu : Hᶜ.Adj v u) (bv : H.Adj b v) (cu : H.Adj c u)
      (au : H.Adj a u) (av : H.Adj a v) : ReachMiddle H a b c
  | marked {a b c : U} (w : U) (aw : H.Adj a w)
      (wb : Hᶜ.Adj w b) (wc : Hᶜ.Adj w c)
      (step : ReachMiddle H w b c) : ReachMiddle H a b c
  | other {a b c : U} (w : U) (cw : H.Adj c w)
      (aw : Hᶜ.Adj a w) (bw : Hᶜ.Adj b w)
      (step : ReachMiddle H a b w) : ReachMiddle H a b c
  | swap {a b c : U} (step : ReachMiddle H a c b) : ReachMiddle H a b c

/-- From a single independent triple, each choice of marked token
has its own route to a middle position. -/
def Trapped (H : SimpleGraph U) : Prop :=
  ∃ a b c, Safe H a b c ∧ ReachMiddle H a b c ∧
    ReachMiddle H b c a ∧ ReachMiddle H c a b

variable {H : SimpleGraph U} {G : SimpleGraph V} {a b c : U}

theorem map_middle (e : SimpleGraph.Embedding H G) (h : ReachMiddle H a b c) :
    ReachMiddle G (e a) (e b) (e c) := by
  have adj {x y : U} : H.Adj x y → G.Adj (e x) (e y) := e.map_rel_iff.mpr
  have co {x y : U} : Hᶜ.Adj x y → Gᶜ.Adj (e x) (e y) :=
    (SimpleGraph.Embedding.complEquiv e).map_rel_iff.mpr
  induction h with
  | middle u v bu cv vu bv cu au av =>
    exact .middle _ _ (co bu) (co cv) (co vu) (adj bv) (adj cu) (adj au) (adj av)
  | marked w aw wb wc _ ih => exact .marked _ (adj aw) (co wb) (co wc) ih
  | other w cw aw bw _ ih => exact .other _ (adj cw) (co aw) (co bw) ih
  | swap _ ih => exact .swap ih

theorem trapped_up (e : SimpleGraph.Embedding H G) (h : Trapped H) : Trapped G := by
  obtain ⟨x, y, z, ⟨a₁, a₂, a₃⟩, r₁, r₂, r₃⟩ := h
  have co {u v : U} : Hᶜ.Adj u v → Gᶜ.Adj (e u) (e v) :=
    (SimpleGraph.Embedding.complEquiv e).map_rel_iff.mpr
  exact ⟨_, _, _, ⟨co a₁, co a₂, co a₃⟩, map_middle e r₁, map_middle e r₂, map_middle e r₃⟩

end Ehb
