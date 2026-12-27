import ListEdgeColoringPfaffianAndBurnsideSystems.LecGalKernel
import ListEdgeColoringPfaffianAndBurnsideSystems.LecGalStars

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec.Galvin

variable {E A B : Type} {L : E → A} {R : E → B} {s : Finset E} {c : E → ℕ}

/-- At the left endpoint small colours win. At the right large colours win.
The two arcs on parallel edges are distinct. -/
def Better (L : E → A) (R : E → B) (c : E → ℕ) (x y : E) : Prop :=
  (L x = L y ∧ c y < c x) ∨ (R x = R y ∧ c x < c y)

variable {x y : E}

theorem better_line (h : Better L R c x y) : Line L R x y := by
  constructor
  · rintro rfl
    exact h.elim (fun p => (Nat.lt_irrefl _ p.2)) (fun p => (Nat.lt_irrefl _ p.2))
  exact h.imp And.left And.left

theorem ProperOn.orientation (hp : ProperOn L R s c) :
    OrientationOn (Line L R) (Better L R c) s := by
  intro x hx y hy
  constructor
  · intro h
    rcases Nat.lt_or_gt_of_ne (hp x hx y hy h) with lt | gt
    · rcases h.2 with l | r
      · exact .inr (.inl ⟨l.symm, lt⟩)
      exact .inl (.inr ⟨r, lt⟩)
    rcases h.2 with l | r
    · exact .inl (.inl ⟨l, gt⟩)
    exact .inr (.inr ⟨r.symm, gt⟩)
  exact fun h => h.elim better_line (fun p => line_symm L R (better_line p))

noncomputable def proposals (L : E → A) (s : Finset E) (c : E → ℕ) : Finset E := by
  classical
  exact s.filter (fun x => ∀ y ∈ s, L x = L y → c x ≤ c y)

@[simp] theorem mem_proposals :
    x ∈ proposals L s c ↔ x ∈ s ∧ ∀ y ∈ s, L x = L y → c x ≤ c y := by
  classical
  exact Finset.mem_filter

theorem proposals_subset : proposals L s c ⊆ s :=
  fun _ h => (mem_proposals.mp h).1

theorem proposals_absorb (hx : x ∈ s) (hn : x ∉ proposals L s c) :
    ∃ y ∈ proposals L s c, Better L R c x y := by
  have hne : (star L s (L x)).Nonempty := ⟨x, mem_star.mpr ⟨hx, rfl⟩⟩
  obtain ⟨y, hy, hm⟩ := Finset.exists_min_image _ c hne
  obtain ⟨hy', hyx⟩ := mem_star.mp hy
  refine ⟨y, mem_proposals.mpr ⟨hy', fun z hz hl =>
    hm z (mem_star.mpr ⟨hz, hl.symm.trans hyx⟩)⟩, .inl ⟨hyx.symm, ?_⟩⟩
  by_contra! h
  exact hn (mem_proposals.mpr ⟨hx, fun z hz hl =>
    h.trans (hm z (mem_star.mpr ⟨hz, hl.symm⟩))⟩)

theorem proposals_conflict (hp : ProperOn L R s c)
    (h : ¬ Independent (Line L R) (proposals L s c)) :
    ∃ x ∈ s, ∃ y ∈ proposals L s c, R x = R y ∧ c x < c y := by
  unfold Independent at h
  push Not at h
  obtain ⟨x, hx, y, hy, adj⟩ := h
  obtain ⟨hx', hmx⟩ := mem_proposals.mp hx
  obtain ⟨hy', hmy⟩ := mem_proposals.mp hy
  have hne := hp x hx' y hy' adj
  rcases adj.2 with l | r
  · exact (hne (le_antisymm (hmx y hy' l) (hmy x hx' l.symm))).elim
  rcases Nat.lt_or_gt_of_ne hne with lt | gt
  · exact ⟨x, hx', y, hy, r, lt⟩
  exact ⟨y, hy', x, hx, r.symm, gt⟩

variable [DecidableEq E]

/-- Reject x in favour of y. If y loses later it must lose at the right
endpoint, so the eventual winner there still outranks x. -/
theorem restore_rejected (hy : y ∈ proposals L s c) (hr : R x = R y)
    (lt : c x < c y) {t : Finset E}
    (hk : Kernel (Line L R) (Better L R c) (s.erase x) t) :
    Kernel (Line L R) (Better L R c) s t := by
  refine ⟨hk.1.trans (Finset.erase_subset _ _), hk.2.1, ?_⟩
  intro e he hn
  by_cases h : e = x
  · subst e
    by_cases hyt : y ∈ t
    · exact ⟨y, hyt, .inr ⟨hr, lt⟩⟩
    have yne : y ≠ x := fun h' => lt.ne (congrArg c h'.symm)
    obtain ⟨z, hz, hzy⟩ := hk.2.2 y (Finset.mem_erase.mpr ⟨yne, proposals_subset hy⟩) hyt
    rcases hzy with hL | hR
    · have hzs := (Finset.mem_erase.mp (hk.1 hz)).2
      exact (Nat.not_lt_of_le ((mem_proposals.mp hy).2 z hzs hL.1) hL.2).elim
    exact ⟨z, hz, .inr ⟨hr.trans hR.1, lt.trans hR.2⟩⟩
  exact hk.2.2 e (Finset.mem_erase.mpr ⟨h, he⟩) hn

theorem stable_matching (hp : ProperOn L R s c) :
    ∃ t, Kernel (Line L R) (Better L R c) s t := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hi : Independent (Line L R) (proposals L s c)
    · exact ⟨_, proposals_subset, hi, fun _ hx hn => proposals_absorb hx hn⟩
    obtain ⟨x, hx, y, hy, hr, lt⟩ := proposals_conflict hp hi
    obtain ⟨t, hk⟩ := ih _ (Finset.erase_ssubset hx) (hp.mono (Finset.erase_subset _ _))
    exact ⟨t, restore_rejected hy hr lt hk⟩

theorem ProperOn.perfect (hp : ProperOn L R s c) :
    KernelPerfectOn (Line L R) (Better L R c) s :=
  fun _ h => stable_matching (hp.mono h)

end Lec.Galvin
