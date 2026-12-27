import ListEdgeColoringPfaffianAndBurnsideSystems.LecGalPeel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec.Galvin

variable {E A B : Type} {L : E → A} {R : E → B} {s : Finset E} {c : E → ℕ}

variable {m : Finset E} {e : E}

noncomputable def localDegree (L : E → A) (R : E → B) (s : Finset E) (e : E) : ℕ :=
  max (star L s (L e)).card (star R s (R e)).card

theorem localDegree_mono {t : Finset E} (h : t ⊆ s) :
    localDegree L R t e ≤ localDegree L R s e :=
  max_le_max (Finset.card_le_card (star_mono L _ h)) (Finset.card_le_card (star_mono R _ h))

theorem localDegree_le (L : E → A) (R : E → B) (s : Finset E) (e : E) :
    localDegree L R s e ≤ degree L R s := by
  obtain ⟨hl, hr⟩ := degree_le_iff.mp (le_refl (degree L R s))
  exact max_le (hl _) (hr _)

variable [DecidableEq E]

theorem Hits.decrease (hs : Hits L m e) (hm : m ⊆ s) :
    (star L (s \ m) (L e)).card < (star L s (L e)).card := by
  obtain ⟨x, hx, hL⟩ := hs
  rw [hL]
  exact star_strict L Finset.sdiff_subset (hm hx) (fun h => (Finset.mem_sdiff.mp h).2 hx)

theorem Peel.decrease (h : Peel L R s m) (he : e ∈ s) (hs : Hits L m e) :
    localDegree L R (s \ m) e < localDegree L R s e := by
  apply max_lt
  · exact (hs.decrease h.1).trans_le (le_max_left _ _)
  by_cases hle : (star L s (L e)).card ≤ (star R s (R e)).card
  · exact ((h.2.2 e he hs hle).decrease h.1).trans_le (le_max_right _ _)
  have lt := lt_of_not_ge hle
  exact lt_of_le_of_lt (Finset.card_le_card (star_mono R _ Finset.sdiff_subset))
    (lt.trans_le (le_max_left _ _))

def prepend (m : Finset E) (c : E → ℕ) (e : E) : ℕ :=
  if e ∈ m then 0 else c e + 1

theorem prepend_proper (hm : Independent (Line L R) m)
    (hc : ProperOn L R (s \ m) c) : ProperOn L R s (prepend m c) := by
  intro x hx y hy hxy
  by_cases hxm : x ∈ m
  · have hym : y ∉ m := fun hym => hm x hxm y hym hxy
    simp [prepend, hxm, hym]
  by_cases hym : y ∈ m
  · simp [prepend, hxm, hym]
  have ne := hc x (Finset.mem_sdiff.mpr ⟨hx, hxm⟩) y (Finset.mem_sdiff.mpr ⟨hy, hym⟩) hxy
  simp [prepend, hxm, hym, ne]

theorem out_first (L : E → A) (R : E → B) (he : e ∈ m) (hes : e ∈ s) (c : E → ℕ) :
    (out (Better L R (prepend m c)) s e).card < localDegree L R s e := by
  refine lt_of_lt_of_le ?_ (le_max_right _ _)
  apply Finset.card_lt_card
  have sub : out (Better L R (prepend m c)) s e ⊆ star R s (R e) := by
    intro x hx
    obtain ⟨hxs, hxr⟩ := mem_out.mp hx
    rcases hxr with hl | hr
    · have lt := hl.2
      simp [prepend, he] at lt
    exact mem_star.mpr ⟨hxs, hr.1.symm⟩
  apply (Finset.ssubset_iff_of_subset sub).mpr
  exact ⟨e, mem_star.mpr ⟨hes, rfl⟩, fun h => (better_line (mem_out.mp h).2).1 rfl⟩

theorem out_remaining (hne : e ∉ m) {x : E}
    (hx : x ∈ out (Better L R (prepend m c)) s e) :
    x ∈ out (Better L R c) (s \ m) e ∨ x ∈ m ∧ L e = L x := by
  obtain ⟨hxs, hb⟩ := mem_out.mp hx
  by_cases hxm : x ∈ m
  · right
    refine ⟨hxm, ?_⟩
    rcases hb with hl | hr
    · exact hl.1
    have lt := hr.2
    simp [prepend, hxm] at lt
  left
  refine mem_out.mpr ⟨Finset.mem_sdiff.mpr ⟨hxs, hxm⟩, ?_⟩
  simpa [Better, prepend, hne, hxm] using hb

end Lec.Galvin
