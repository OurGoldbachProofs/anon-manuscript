import ListEdgeColoringPfaffianAndBurnsideSystems.LecGalLocalDegree
import ListEdgeColoringPfaffianAndBurnsideSystems.LecGalOnline

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec.Galvin

variable {E A B : Type} {L : E → A} {R : E → B} {s : Finset E} {c : E → ℕ}

variable [DecidableEq E] {m : Finset E}

theorem Peel.budget (h : Peel L R s m)
    (hc : ∀ e ∈ s \ m, (out (Better L R c) (s \ m) e).card < localDegree L R (s \ m) e) :
    ∀ e ∈ s, (out (Better L R (prepend m c)) s e).card < localDegree L R s e := by
  intro e he
  by_cases hem : e ∈ m
  · exact out_first L R hem he c
  have old := hc e (Finset.mem_sdiff.mpr ⟨he, hem⟩)
  by_cases hit : Hits L m e
  · have lt := h.decrease he hit
    obtain ⟨y, hym, hLy⟩ := hit
    have sub : out (Better L R (prepend m c)) s e ⊆ insert y (out (Better L R c) (s \ m) e) := by
      intro x hx
      rcases out_remaining hem hx with hrest | ⟨hxm, hl⟩
      · exact Finset.mem_insert_of_mem hrest
      have eq : x = y := by
        by_contra hne
        exact h.2.1 x hxm y hym ⟨hne, .inl (hl.symm.trans hLy)⟩
      exact Finset.mem_insert.mpr (.inl eq)
    have le := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
    omega
  have sub : out (Better L R (prepend m c)) s e ⊆ out (Better L R c) (s \ m) e := by
    intro x hx
    rcases out_remaining hem hx with hrest | ⟨hxm, hl⟩
    · exact hrest
    exact (hit ⟨x, hxm, hl⟩).elim
  exact (Finset.card_le_card sub).trans_lt (old.trans_le (localDegree_mono Finset.sdiff_subset))

theorem local_orientation (L : E → A) (R : E → B) (s : Finset E) :
    ∃ c : E → ℕ, ProperOn L R s c ∧
      ∀ e ∈ s, (out (Better L R c) s e).card < localDegree L R s e := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨m, hm, h⟩ := exists_peel L R hs
      obtain ⟨c, hc, hb⟩ := ih _ (Finset.sdiff_ssubset h.1 hm)
      exact ⟨prepend m c, prepend_proper h.2.1 hc, h.budget hb⟩
    exact ⟨fun _ => 0, fun x hx => (hs ⟨x, hx⟩).elim, fun x hx => (hs ⟨x, hx⟩).elim⟩

theorem local_win {f : E → ℕ} (h : ∀ e ∈ s, localDegree L R s e ≤ f e) :
    Win (Line L R) s f := by
  obtain ⟨c, hp, hb⟩ := local_orientation L R s
  exact kernel_win hp.perfect (fun e he => (hb e he).trans_le (h e he))

/-- The local edge-painting theorem of Borodin, Kostochka, Woodall and Schauz.
The token count is the larger of the two endpoint degrees, edge by edge. -/
theorem local_galvin [Fintype E] (L : E → A) (R : E → B) :
    EdgePaintable L R (localDegree L R Finset.univ) :=
  local_win (fun _ _ => le_rfl)

theorem local_galvin_lists [Fintype E] (L : E → A) (R : E → B) :
    Choosable (Line L R) (localDegree L R Finset.univ) :=
  Paintable.choosable (local_galvin L R)

end Lec.Galvin
