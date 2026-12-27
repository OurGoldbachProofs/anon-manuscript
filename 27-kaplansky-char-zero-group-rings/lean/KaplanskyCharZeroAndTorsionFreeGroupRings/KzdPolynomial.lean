import KaplanskyCharZeroAndTorsionFreeGroupRings.KzdIndependence

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace KaplanskyCharZeroAndTorsionFreeGroupRings

noncomputable def polyBand (w : Level) := AddSubgroup.closure
  {x : BinaryRing | ∃ i, w ≤ level i ∧ x = atom i}

theorem polyMem {w : Level} {i : IndexP} (h : w ≤ level i) : atom i ∈ polyBand w :=
  AddSubgroup.subset_closure ⟨i,h,rfl⟩

theorem polyMono {v w : Level} (h : v ≤ w) : polyBand w ≤ polyBand v := by
  apply AddSubgroup.closure_mono
  rintro _ ⟨i,hi,rfl⟩
  exact ⟨i,h.trans hi,rfl⟩

def represented (w : Level) (x : BinaryRing) : Prop :=
  ∃ s : Finset IndexP, (∀ i ∈ s, w ≤ level i) ∧ ∑ i ∈ s, atom i = x

theorem toggle {w : Level} {x : BinaryRing} (h : represented w x)
    {i : IndexP} (hi : w ≤ level i) : represented w (atom i+x) := by
  obtain ⟨s,hs,rfl⟩ := h
  by_cases c : i ∈ s
  · refine ⟨s.erase i,fun j hj => hs j (Finset.mem_of_mem_erase hj),?_⟩
    rw [← Finset.add_sum_erase s atom c, ← add_assoc, binTwo, zero_add]
  · refine ⟨insert i s,?_, (Finset.sum_insert c).trans rfl⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hi
    exact hs j hj

theorem representedAdd {w : Level} {x y : BinaryRing} (h : represented w x) (k : represented w y) :
    represented w (x+y) := by
  obtain ⟨s,hs,rfl⟩ := h
  induction s using Finset.induction_on with
  | empty => simpa using k
  | @insert i s c ih =>
    rw [Finset.sum_insert c, add_assoc]
    exact toggle (ih (fun j hj => hs j (Finset.mem_insert_of_mem hj))) (hs i (by simp))

theorem polyRepresentation {w : Level} {x : BinaryRing} (h : x ∈ polyBand w) :
    represented w x := by
  induction h using AddSubgroup.closure_induction with
  | mem a ha =>
    obtain ⟨i,hi,rfl⟩ := ha
    exact ⟨{i},by simpa using hi,Finset.sum_singleton _ _⟩
  | zero => exact ⟨∅,by simp,Finset.sum_empty⟩
  | add a b _ _ ih jh => exact representedAdd ih jh
  | neg a _ ih => rw [binNeg]; exact ih

theorem lowExcluded (i : IndexP) : atom i ∉ polyBand (level i+epsP) := by
  intro h
  obtain ⟨s,hs,e⟩ := polyRepresentation h
  have hn : i ∉ s := fun h' => (lt_add_of_pos_right (level i) epsPos).not_ge (hs i h')
  exact independentSum (insert i s) (Finset.insert_nonempty _ _)
    (by rw [Finset.sum_insert hn, e, binTwo])

theorem polyLeading {w : Level} {x : BinaryRing} (h : x ∈ polyBand w) (ne : x ≠ 0) :
    ∃ v, initial v x := by
  obtain ⟨s,_,rfl⟩ := polyRepresentation h
  have ns : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by intro e; simp [e] at ne)
  obtain ⟨i,hi,hm⟩ := s.exists_min_image level ns
  refine ⟨level i,i,rfl,?_⟩
  rw [← Finset.sum_erase_add s atom hi, add_sub_cancel_right]
  apply AddSubgroup.sum_mem
  intro j hj
  obtain ⟨n,hj⟩ := Finset.mem_erase.mp hj
  exact bandMono (epsLe ((hm j hj).lt_of_ne fun e => n (levelInj e.symm))) (bandAtom j)

end KaplanskyCharZeroAndTorsionFreeGroupRings
