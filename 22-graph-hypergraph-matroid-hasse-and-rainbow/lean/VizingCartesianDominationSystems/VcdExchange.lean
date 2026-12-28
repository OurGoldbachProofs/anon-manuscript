import VizingCartesianDominationSystems.VcdRegion

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V : Type*} {G : SimpleGraph V} {S C D : Finset V} {c d : V}

theorem exchanged [DecidableEq V] (hg : Chordal G) (hcd : Near G c d)
    (hc : Covers G (S.erase d) C) (hd : Covers G (S.erase c) D)
    (hmc : ¬ Hits G C d) (hmd : ¬ Hits G D c) (hc' : Hits G C c) :
    2 * cost G S ≤ C.card + D.card + 1 := by
  let R := Inside G c d C
  have di : R d := by
    refine ⟨{d},by simp,by simp,joined_one G d,fun y hy => ?_⟩
    rw [Finset.mem_singleton.mp hy]
    rintro ⟨_,u,hu,_,he⟩
    exact hmc ⟨_,hu,turn G he⟩
  have co : ¬ R c := by
    obtain ⟨u,hu,he⟩ := hc'
    exact fun h => inside_clear G c d C h ⟨near_self G _,u,hu,he,turn G he⟩
  have noD {x : V} (hx : x ∈ D) : ¬ Boundary G c C x :=
    fun h => hmd ⟨_,hx,h.1⟩
  let A := select C R
  let B := select D R
  let E := select C (fun y => ¬ R y)
  let F := select D (fun y => ¬ R y)
  have hk : Covers G S (insert c (A ∪ F)) := by
    intro x hx
    by_cases he : Near G x c
    · exact ⟨_,Finset.mem_insert_self _ _,he⟩
    have nx : ¬ Boundary G c C x := fun h => he (turn G h.1)
    by_cases hi : R x
    · have ne : x ≠ d := fun e => he (by rw [e]; exact turn G hcd)
      obtain ⟨u,hu,hn⟩ := hc _ (Finset.mem_erase.mpr ⟨ne,hx⟩)
      have ha : u ∈ A := selected.mpr ⟨hu,inside_center G c d C hg hcd hi hu hn⟩
      exact ⟨_,Finset.mem_insert_of_mem (Finset.mem_union_left _ ha),hn⟩
    · have ne : x ≠ c := fun e => he (Or.inl e)
      obtain ⟨u,hu,hn⟩ := hd _ (Finset.mem_erase.mpr ⟨ne,hx⟩)
      have hf : u ∈ F := selected.mpr
        ⟨hu,fun h => hi (inside_extend G c d C h (turn G hn) nx)⟩
      exact ⟨_,Finset.mem_insert_of_mem (Finset.mem_union_right _ hf),hn⟩
  have hl : Covers G S (E ∪ B) := by
    intro x hx
    by_cases hi : R x
    · have ne : x ≠ c := fun e => co (e ▸ hi)
      obtain ⟨u,hu,hn⟩ := hd _ (Finset.mem_erase.mpr ⟨ne,hx⟩)
      exact ⟨u,Finset.mem_union_right _ (selected.mpr
        ⟨hu,inside_extend G c d C hi hn (noD hu)⟩),hn⟩
    · by_cases hb : Boundary G c C x
      · obtain ⟨_,u,hu,he,hn⟩ := hb
        have ho : ¬ R u := fun h => inside_clear G c d C h ⟨he,u,hu,he,near_self G _⟩
        exact ⟨_,Finset.mem_union_left _ (selected.mpr ⟨hu,ho⟩),turn G hn⟩
      · have ne : x ≠ d := fun e => hi (e.symm ▸ di)
        obtain ⟨u,hu,hn⟩ := hc _ (Finset.mem_erase.mpr ⟨ne,hx⟩)
        have ho : ¬ R u := fun h => hi (inside_extend G c d C h (turn G hn) hb)
        exact ⟨_,Finset.mem_union_left _ (selected.mpr ⟨hu,ho⟩),hn⟩
  have i := (cost_le G hk).trans (Finset.card_insert_le _ _)
  have j := (cost_le G hl).trans (Finset.card_union_le _ _)
  have e : A.card + E.card = C.card := split_card _ _
  have f : B.card + F.card = D.card := split_card _ _
  have := Finset.card_union_le A F
  omega

end VizingCartesianDominationSystems
