import TutteFlowBoundaryPotentialSystems.TfbContraction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Tfb

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  {G : Network V E} {X : Finset V} {a : V}

/-- The unrooted side of a bond in the quotient is a strict subset of the shore.
    An edge on the root side cannot be a loop formed by folding the exterior. -/
theorem unrooted_strict (ha : a ∈ Xᶜ) {T : Finset (Kept Xᶜ a)}
    (ht : EssentialBond (folded G (foldTo Xᶜ a)) T) (out : foldTo Xᶜ a a ∉ T) :
    pullShore (foldTo Xᶜ a) T ⊂ X := by
  constructor
  · intro u hu
    rw [mem_pull] at hu
    by_contra hn
    exact out ((fold_agree a (Finset.mem_compl.mpr hn) ha) ▸ hu)
  · intro sub
    obtain ⟨e,he⟩ := ht.1.2
    obtain ⟨_,hs,ht',ne⟩ := Finset.mem_filter.mp he
    apply ne
    exact fold_agree a
      (Finset.mem_compl.mpr (fun hu => Finset.mem_compl.mp hs ((mem_pull (foldTo Xᶜ a) _ _).mp (sub hu))))
      (Finset.mem_compl.mpr (fun hv => Finset.mem_compl.mp ht' ((mem_pull (foldTo Xᶜ a) _ _).mp (sub hv))))

theorem rooted_gap {K : ℕ} (gap : Gap G 6 K) (ha : a ∈ Xᶜ) (link : Linked G Xᶜ)
    (least : ∀ U, EssentialBond G U → (rim G U).card ≤ 5 → X.card ≤ U.card) :
    Gap (folded G (foldTo Xᶜ a)) 0 K := by
  let p := foldTo Xᶜ a
  have half (T : Finset (Kept Xᶜ a)) (ht : EssentialBond (folded G p) T)
      (out : p a ∉ T) : K ≤ (rim (folded G p) T).card := by
    have hb := pull_bond p (fold_onto _ _) (fold_fibers ha link) ht
    have strict := Finset.card_lt_card (unrooted_strict ha ht out)
    rw [← pull_rim]
    apply gap _ hb
    by_contra! low
    exact strict.not_ge (least (pullShore p T) hb (Nat.le_of_lt_succ low))
  intro T ht _
  by_cases mem : p a ∈ T
  · rw [← rim_flip]
    exact half _ ⟨essential_reverse ht.1, ht.2.2, by rw [compl_compl]; exact ht.2.1⟩
      (by simp [mem])
  · exact half T ht mem

theorem folded_essential [DecidableEq E] (ha : a ∈ Xᶜ) {S : Finset V}
    (hs : S ⊆ X) (inside : (spanEdges G S).Nonempty)
    (outside : (spanEdges G Sᶜ \ spanEdges G Xᶜ).Nonempty) :
    Essential (folded G (foldTo Xᶜ a)) (S.image (foldTo Xᶜ a)) ∧
      rim (folded G (foldTo Xᶜ a)) (S.image (foldTo Xᶜ a)) = rim G S := by
  let p := foldTo Xᶜ a
  have imageS (u : V) : p u ∈ S.image p ↔ u ∈ S := by
    constructor
    · intro hu
      obtain ⟨v,hv,he⟩ := Finset.mem_image.mp hu
      have vu : u = v := (fold_single ha (by simpa using hs hv : v ∉ Xᶜ) u).mp he.symm
      exact vu ▸ hv
    · exact Finset.mem_image_of_mem p
  have equal : pullShore p (S.image p) = S := by
    ext u
    exact (mem_pull _ _ _).trans (imageS u)
  refine ⟨⟨?_,?_⟩, ?_⟩
  · obtain ⟨e,he⟩ := inside
    obtain ⟨hu,hs',ht',ne⟩ := Finset.mem_filter.mp he
    exact ⟨e, Finset.mem_filter.mpr ⟨hu, (imageS _).mpr hs', (imageS _).mpr ht',
      fun eq => ne ((fold_single ha (by simpa using hs ht' : G.tgt e ∉ Xᶜ) _).mp eq)⟩⟩
  · obtain ⟨e,he⟩ := outside
    obtain ⟨he,hn⟩ := Finset.mem_sdiff.mp he
    obtain ⟨hu,hs',ht',ne⟩ := Finset.mem_filter.mp he
    refine ⟨e, Finset.mem_filter.mpr ⟨hu, ?_, ?_, ?_⟩⟩
    · exact Finset.mem_compl.mpr (fun h => Finset.mem_compl.mp hs' ((imageS _).mp h))
    · exact Finset.mem_compl.mpr (fun h => Finset.mem_compl.mp ht' ((imageS _).mp h))
    · intro eq
      apply hn
      exact Finset.mem_filter.mpr ⟨hu, by
        by_contra n
        exact ne ((fold_single ha n (G.tgt e)).mp eq.symm).symm, by
        by_contra n
        exact ne ((fold_single ha n (G.src e)).mp eq), ne⟩
  · rw [← pull_rim, equal]

theorem within_least_shore [DecidableEq E] {K : ℕ} (h : EdgeConnected G 4)
    (gap : Gap G 6 K) (hx : EssentialBond G X)
    (least : ∀ U, EssentialBond G U → (rim G U).card ≤ 5 → X.card ≤ U.card)
    (S : Finset V) (hs : S ⊂ X) (inside : (spanEdges G S).Nonempty)
    (outside : (spanEdges G Sᶜ \ spanEdges G Xᶜ).Nonempty) : K ≤ (rim G S).card := by
  obtain ⟨a,ha⟩ := hx.2.2.1
  obtain ⟨ess, rimEq⟩ := folded_essential ha hs.1 inside outside
  have conn := folded_connected (foldTo Xᶜ a) (fold_onto _ _) h
  obtain ⟨T,hT,le⟩ := extract_bond conn _ ess
  rw [rimEq] at le
  exact (rooted_gap gap ha hx.2.2 least T hT (Nat.zero_le _)).trans le

end Tfb
