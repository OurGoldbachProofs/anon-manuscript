import VizingCartesianDominationSystems.VcdJoined

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V : Type*} {G : SimpleGraph V}

theorem edge_separator (h : Chordal G) {c u : V} (e : Near G c u) (S : Finset V)
    (hs : Joined G S) (hc : Hits G S c) (hu : Hits G S u) :
    ∃ y ∈ S, Near G c y ∧ Near G u y := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨a,ha,hca⟩ := hc
    obtain ⟨b,hb,hub⟩ := hu
    by_cases hab : a = b
    · exact ⟨b,hb,hab ▸ hca,hub⟩
    let T := insert c (insert u S)
    have sc : c ∈ T := by simp [T]
    have su : u ∈ T := by simp [T]
    have sub : S ⊆ T := fun _ hy => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hy)
    obtain ⟨x,hx,hp⟩ := h T ⟨c,sc⟩
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact ⟨a,ha,hca,hp _ su _ (sub ha) e hca⟩
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact ⟨b,hb,hp _ sc _ (sub hb) (turn G e) hub,hub⟩
    have ex : ∃ z ∈ S, z ≠ x ∧ Near G x z := by
      by_cases eq : x = a
      · exact joined_neighbor G hs hx hb (eq.symm ▸ hab)
      · exact joined_neighbor G hs hx ha eq
    obtain ⟨z,hz,hn,hxz⟩ := ex
    have ht : Joined G (S.erase x) := joined_delete G hs
      (fun i hi j hj => hp _ (sub hi) _ (sub hj)) hz hn hxz
    have hh (v w : V) (hv : v ∈ T) (hw : w ∈ S) (he : Near G v w) :
        Hits G (S.erase x) v := by
      by_cases hwe : w = x
      · exact ⟨z,Finset.mem_erase.mpr ⟨hn,hz⟩,hp _ hv _ (sub hz) (turn G (hwe ▸ he)) hxz⟩
      · exact ⟨w,Finset.mem_erase.mpr ⟨hwe,hw⟩,he⟩
    obtain ⟨v,hv,h1,h2⟩ := ih (S.erase x) (Finset.erase_ssubset hx) ht
      (hh c a sc ha hca) (hh u b su hb hub)
    exact ⟨v,(Finset.mem_erase.mp hv).2,h1,h2⟩

end VizingCartesianDominationSystems
