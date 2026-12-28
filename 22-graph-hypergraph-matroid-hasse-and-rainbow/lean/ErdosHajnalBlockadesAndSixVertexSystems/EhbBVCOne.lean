import ErdosHajnalBlockadesAndSixVertexSystems.EhbBTraceBound
import Mathlib.Combinatorics.SimpleGraph.Hasse

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {U V : Type}

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y z : V}

/-- Four explicit rows refute a VC dimension of at most one. -/
theorem vc_four_rows (hne : x ≠ y) {a b c d : V}
    (ax : G.Adj a x) (ay : G.Adj a y)
    (bx : G.Adj b x) (by' : ¬G.Adj b y)
    (cx : ¬G.Adj c x) (cy : G.Adj c y)
    (dx : ¬G.Adj d x) (dy : ¬G.Adj d y) : 2 ≤ (traces G).vcDim := by
  have h : (traces G).Shatters {x,y} := by
    intro T ht
    obtain ⟨w,wx,wy⟩ : ∃ w, (G.Adj w x ↔ x ∈ T) ∧ (G.Adj w y ↔ y ∈ T) := by
      by_cases hx : x ∈ T <;> by_cases hy : y ∈ T
      · exact ⟨a,iff_of_true ax hx,iff_of_true ay hy⟩
      · exact ⟨b,iff_of_true bx hx,iff_of_false by' hy⟩
      · exact ⟨c,iff_of_false cx hx,iff_of_true cy hy⟩
      · exact ⟨d,iff_of_false dx hx,iff_of_false dy hy⟩
    obtain ⟨N,hn,e⟩ := traces_member G w
    refine ⟨N,hn,?_⟩
    ext u
    rw [Finset.mem_inter,e]
    constructor
    · rintro ⟨hmem,hadj⟩
      rcases Finset.mem_insert.mp hmem with h|h
      · subst u
        exact wx.mp hadj
      · have hu := Finset.mem_singleton.mp h
        subst u
        exact wy.mp hadj
    · intro hu
      refine ⟨ht hu,?_⟩
      rcases Finset.mem_insert.mp (ht hu) with e'|e'
      · subst u
        exact wx.mpr hu
      · have he := Finset.mem_singleton.mp e'
        subst u
        exact wy.mpr hu
  simpa only [Finset.card_pair hne] using h.card_le_vcDim

/-- Every edge in a triangle dominates the entire graph. -/
theorem vc_one_dominates (hd : (traces G).vcDim ≤ 1)
    (h : G.Adj x y) (hx : G.Adj z x) (hy : G.Adj z y) (w : V) :
    G.Adj w x ∨ G.Adj w y := by
  by_contra! hn
  have hu := vc_four_rows h.ne hx hy h.symm (G.loopless.irrefl _) (G.loopless.irrefl _) h hn.1 hn.2
  omega

/-- Any two vertices have a common neighbor if a triangle is present. -/
theorem vc_one_common (hd : (traces G).vcDim ≤ 1)
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x) (a b : V) :
    ∃ w, G.Adj w a ∧ G.Adj w b := by
  have e₁ := vc_one_dominates hd hxy hzx hyz.symm
  have e₂ := vc_one_dominates hd hyz hxy hzx.symm
  have e₃ := vc_one_dominates hd hzx hyz hxy.symm
  by_cases h : G.Adj a x
  · by_cases h' : G.Adj b x
    · exact ⟨x,h.symm,h'.symm⟩
    rcases e₂ a with e|e
    · exact ⟨y,e.symm,((e₁ b).resolve_left h').symm⟩
    · exact ⟨z,e.symm,((e₃ b).resolve_right h').symm⟩
  · rcases e₂ b with e|e
    · exact ⟨y,((e₁ a).resolve_left h).symm,e.symm⟩
    · exact ⟨z,((e₃ a).resolve_right h).symm,e.symm⟩

theorem vc_one_triangle_cograph (hd : (traces G).vcDim ≤ 1)
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x) :
    InducedFree (SimpleGraph.pathGraph 4) G := by
  rintro ⟨e⟩
  obtain ⟨w,hw,hw'⟩ := vc_one_common hd hxy hyz hzx (e 0) (e 1)
  have edge : G.Adj (e 0) (e 1) := e.map_rel_iff.mpr (by decide)
  rcases vc_one_dominates hd edge hw hw' (e 3) with h|h
  · exact (by decide : ¬(SimpleGraph.pathGraph 4).Adj 3 0) (e.map_rel_iff.mp h)
  · exact (by decide : ¬(SimpleGraph.pathGraph 4).Adj 3 1) (e.map_rel_iff.mp h)

end Ehb
