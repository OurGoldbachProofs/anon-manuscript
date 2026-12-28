import VizingCartesianDominationSystems.VcdCutPieces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {W : Type*} [Fintype W] (H : SimpleGraph W)

theorem few_vertices_aux (n : ℕ) (hn : n ≤ 7) {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hv : Fintype.card V ≤ n) : Sharp G H := by
  classical
  induction n generalizing V with
  | zero =>
    apply small _ H
    have h : gamma G ≤ Fintype.card V := (cost_card G _).trans Finset.card_univ.le
    omega
  | succ n ih =>
    by_cases hg : gamma G ≤ 3
    · exact small hg H
    have ex : ∃ x, ∀ y, Near G x y → x = y := by
      by_contra! h
      have ha := nonisolated G Finset.univ fun x _ => by
        obtain ⟨y,he,hi⟩ := h x
        exact ⟨y,Finset.mem_univ _,hi,he⟩
      rw [Finset.card_univ] at ha
      unfold gamma at hg
      omega
    obtain ⟨x,hx⟩ := ex
    have hs : Sealed G {x} := by
      intro a ha b he
      rw [Finset.mem_singleton.mp ha] at he
      exact Finset.mem_singleton.mpr (hx _ he).symm
    apply split_sharp hs
    · apply small _ H
      rw [piece_cost hs]
      exact (cost_card _ _).trans (by simp)
    · apply ih (by omega)
      rw [Fintype.card_coe]
      have he : rest {x} = Finset.univ.erase x := by ext; simp [in_rest]
      rw [he,Finset.card_erase_of_mem (Finset.mem_univ x),Finset.card_univ]
      omega

theorem seven_vertices {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hv : Fintype.card V ≤ 7) : Sharp G H :=
  few_vertices_aux H 7 le_rfl G hv

end VizingCartesianDominationSystems
