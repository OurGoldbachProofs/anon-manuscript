import VizingCartesianDominationSystems.VcdSeparator

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V : Type*} (G : SimpleGraph V) (c d : V) (C : Finset V)

def Boundary (x : V) :=
  Near G c x ∧ ∃ u ∈ C, Near G c u ∧ Near G u x

def Inside (x : V) :=
  ∃ S : Finset V, d ∈ S ∧ x ∈ S ∧ Joined G S ∧ ∀ y ∈ S, ¬ Boundary G c C y

theorem inside_clear {x : V} (hx : Inside G c d C x) : ¬ Boundary G c C x := by
  obtain ⟨_,_,h,_,e⟩ := hx
  exact e _ h

theorem inside_extend {x y : V} (hi : Inside G c d C x) (h : Near G x y)
    (hn : ¬ Boundary G c C y) : Inside G c d C y := by
  classical
  obtain ⟨S,hd,hx,hs,he⟩ := hi
  refine ⟨insert y S,Finset.mem_insert_of_mem hd,Finset.mem_insert_self _ _,
    joined_add G hs hx h,fun z hz => ?_⟩
  rcases Finset.mem_insert.mp hz with rfl|hz
  · exact hn
  · exact he _ hz

theorem inside_center (hg : Chordal G) (hcd : Near G c d)
    {x u : V} (hx : Inside G c d C x) (hu : u ∈ C) (h : Near G x u) :
    Inside G c d C u := by
  apply inside_extend G c d C hx h
  intro he
  obtain ⟨S,hd,hx,hs,hn⟩ := hx
  obtain ⟨y,hy,hc,hu'⟩ := edge_separator hg he.1 S hs ⟨d,hd,hcd⟩ ⟨x,hx,turn G h⟩
  exact hn _ hy ⟨hc,u,hu,he.1,hu'⟩

end VizingCartesianDominationSystems
