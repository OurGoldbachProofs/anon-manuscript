import VizingCartesianDominationSystems.VcdExchange

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V : Type*} {G : SimpleGraph V}

theorem one_deletion [DecidableEq V] (hg : Chordal G) {S : Finset V}
    {c d : V} (hc : c ∈ S) (hne : c ≠ d) (had : Near G c d) :
    cost G S ≤ cost G (S.erase c) ∨ cost G S ≤ cost G (S.erase d) := by
  by_contra! hn
  have notHit (x : V) (T : Finset V) (h : T.card < cost G S) (ht : Covers G (S.erase x) T) :
      ¬Hits G T x := by
    intro hh
    apply h.not_ge
    apply cost_le
    intro y hy
    by_cases he : y = x
    · exact he.symm ▸ hh
    · exact ht _ (Finset.mem_erase.mpr ⟨he,hy⟩)
  obtain ⟨C,he,hC⟩ := optimal G (S.erase d)
  obtain ⟨D,hf,hD⟩ := optimal G (S.erase c)
  have hh := exchanged hg had hC hD (notHit d C (by omega) hC) (notHit c D (by omega) hD)
    (hC c (Finset.mem_erase.mpr ⟨hne,hc⟩))
  omega

theorem chordal_target (hg : Chordal G) (S : Finset V) :
    ∃ I ⊆ S, Free G I ∧ cost G I = cost G S := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hf : Free G S
    · exact ⟨S,Finset.Subset.refl _,hf,rfl⟩
    unfold Free at hf
    push Not at hf
    obtain ⟨c,hc,d,hd,had,hne⟩ := hf
    have ex : ∃ x ∈ S, cost G S ≤ cost G (S.erase x) :=
      (one_deletion hg hc hne had).elim (fun h => ⟨_,hc,h⟩) (fun h => ⟨_,hd,h⟩)
    obtain ⟨x,hx,ht⟩ := ex
    obtain ⟨I,hi,hf,he⟩ := ih _ (Finset.erase_ssubset hx)
    exact ⟨I,Finset.Subset.trans hi (Finset.erase_subset _ _),hf,
      he.trans (le_antisymm (cost_mono G (Finset.erase_subset _ _)) ht)⟩

theorem chordal [Fintype V] (hg : Chordal G) {W : Type*} [Fintype W]
    (H : SimpleGraph W) : Sharp G H := by
  obtain ⟨I,_,hi,he⟩ := chordal_target hg Finset.univ
  exact independent_target G H hi he

end VizingCartesianDominationSystems
