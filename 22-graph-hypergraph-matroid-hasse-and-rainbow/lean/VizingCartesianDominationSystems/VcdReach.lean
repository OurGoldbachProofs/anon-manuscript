import VizingCartesianDominationSystems.VcdCapacityTwo

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V : Type*} (G : SimpleGraph V) (U T : Finset V)

def Meet (x y : V) : Prop := ∃ a, Near G x a ∧ Near G y a

noncomputable def reachSet :=
  select U fun y => ∃ x ∈ T, Meet G x y

variable [Fintype V]

theorem surplus_two {S P : Finset V} (h : Limited G 2 S) (hp : Pack G P)
    (ht : T ⊆ P) (hu : ∀ y ∈ S, y ∈ P ∨ y ∈ U) :
    S.card + T.card ≤ twoMass G + (reachSet G U T).card := by
  classical
  let A := S \ reachSet G U T
  let w := fun y => bit (y ∈ A) + bit (y ∈ T)
  have hw : TwoLoad G w := by
    intro x
    unfold w
    rw [Finset.sum_add_distrib,bit_ball,bit_ball]
    by_cases he : Hits G T x
    · obtain ⟨v,hv,hx⟩ := he
      have hi : traceNear G A x ⊆ {v} := by
        intro y hy
        obtain ⟨ha,hn⟩ := selected.mp hy
        obtain ⟨hy,hnr⟩ := Finset.mem_sdiff.mp ha
        rcases hu _ hy with e|e
        · exact Finset.mem_singleton.mpr (pack_unique G hp e (ht hv) hn hx)
        · exact (hnr (selected.mpr ⟨e,v,hv,x,turn G hx,turn G hn⟩)).elim
      have hj : traceNear G T x ⊆ traceNear G P x := by
        intro y hy
        exact selected.mpr ⟨ht (selected.mp hy).1,(selected.mp hy).2⟩
      have i := Finset.card_le_card hi
      rw [Finset.card_singleton] at i
      have j := (Finset.card_le_card hj).trans (hp x)
      omega
    · have hi : traceNear G T x = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp (mt (count_hits G T x).mpr he)
      rw [hi,Finset.card_empty,add_zero]
      exact (Finset.card_le_card (fun y hy => selected.mpr
        ⟨(Finset.mem_sdiff.mp (selected.mp hy).1).1,(selected.mp hy).2⟩)).trans (h x)
  have hi := two_max G hw
  unfold w at hi
  rw [Finset.sum_add_distrib,bit_total,bit_total] at hi
  have hh : S.card ≤ A.card + (reachSet G U T).card := by
    unfold A
    rw [Finset.card_sdiff_add_card]
    exact Finset.card_le_card Finset.subset_union_left
  omega

end VizingCartesianDominationSystems
