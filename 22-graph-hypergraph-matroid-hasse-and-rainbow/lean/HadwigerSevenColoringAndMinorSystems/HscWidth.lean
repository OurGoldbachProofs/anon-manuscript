module

public import HadwigerSevenColoringAndMinorSystems.HscCuts

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace HadwigerSevenColoringAndMinorSystems

variable {V : Type} {G H : SimpleGraph V} {d k : ℕ} {s : Finset V}

/-- An elimination characterization of a chordal completion of width at most d. -/
def WidthAtMost (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj), G ≤ H ∧
    ∀ t : Finset V, t.Nonempty → ∃ x ∈ t, (near H t x).card ≤ d ∧ CompleteOn H (near H t x)

theorem width_colors [Fintype V] (hw : WidthAtMost G d) : G.Colorable (d+1) := by
  obtain ⟨J, dec, le, peel⟩ := hw
  have deg : Degenerate J Finset.univ d := by
    intro t _ ht
    obtain ⟨x, hx, low, _⟩ := peel t ht
    exact ⟨x,hx,low⟩
  obtain ⟨c,h⟩ := degenerate_color deg
  exact paint_univ.mp ⟨c, fun x hx y hy e => h x hx y hy (le e)⟩

theorem linked_neighbor {S : Set V} (con : Linked G.Adj S) {x y : V}
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) : ∃ z ∈ S, G.Adj x z := by
  by_contra no
  have step : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → x = a → x = b := by
    intro a _ b hb ab e
    exact (no ⟨b, hb, e.symm ▸ ab⟩).elim
  exact hne (con (fun a => x = a) step x hx y hy rfl)

theorem singleton_forces [DecidableRel G.Adj] (M : Model (⊤ : SimpleGraph (Fin k)) G)
    (within : ∀ i, ∀ x ∈ M.bag i, x ∈ s) {i : Fin k} {x : V}
    (only : ∀ y ∈ M.bag i, y = x) : k ≤ (near G s x).card + 1 := by
  classical
  have pick : ∀ j : ↥(Finset.univ.erase i), ∃ a : ↥(near G s x), a.val ∈ M.bag j.val := by
    intro j
    obtain ⟨u, hu, v, hv, e⟩ := M.touch
      ((SimpleGraph.top_adj i j.val).mpr (Finset.mem_erase.mp j.property).1.symm)
    rw [only u hu] at e
    exact ⟨⟨v, near_mem.mpr ⟨within _ _ hv, e⟩⟩, hv⟩
  choose f hf using pick
  have inj : Function.Injective f := by
    intro a b eq
    exact Subtype.ext (M.unique (hf a) (eq.symm ▸ hf b : (f a).val ∈ M.bag b.val))
  have bound := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin] at bound
  omega

theorem remove_simplicial [DecidableRel G.Adj] [DecidableEq V]
    (M : Model (⊤ : SimpleGraph (Fin k)) G) (within : ∀ i, ∀ y ∈ M.bag i, y ∈ s)
    (x : V) (low : (near G s x).card + 1 < k) (cl : CompleteOn G (near G s x)) :
    ∃ N : Model (⊤ : SimpleGraph (Fin k)) G, ∀ i, ∀ y ∈ N.bag i, y ∈ s.erase x := by
  classical
  have alt : ∀ i, ∃ y ∈ M.bag i, y ≠ x := by
    intro i
    by_contra! none
    exact (Nat.not_le_of_lt low) (singleton_forces M within none)
  have replace : ∀ i, ∀ y ∈ M.bag i, ∃ z ∈ M.bag i, z ≠ x ∧ (y = z ∨ y = x ∧ G.Adj x z) := by
    intro i y hy
    by_cases eq : y = x
    · subst y
      obtain ⟨u, hu, un⟩ := alt i
      obtain ⟨z,hz,e⟩ := linked_neighbor (M.connected i) hy hu un.symm
      exact ⟨z,hz,e.ne',.inr ⟨rfl,e⟩⟩
    exact ⟨y,hy,eq,.inl rfl⟩
  choose f mf ne val using replace
  have edge : ∀ i j, ∀ a (ha : a ∈ M.bag i) b (hb : b ∈ M.bag j), G.Adj a b →
      f i a ha ≠ f j b hb → G.Adj (f i a ha) (f j b hb) := by
    intro i j a ha b hb e diff
    rcases val i a ha with ea | ⟨ea,xa⟩ <;> rcases val j b hb with eb | ⟨eb,xb⟩
    · exact ea ▸ eb ▸ e
    · exact cl _ (near_mem.mpr ⟨within _ _ (mf i a ha), by rw [← ea, ← eb]; exact e.symm⟩)
        _ (near_mem.mpr ⟨within _ _ (mf j b hb), xb⟩) diff
    · exact cl _ (near_mem.mpr ⟨within _ _ (mf i a ha), xa⟩)
        _ (near_mem.mpr ⟨within _ _ (mf j b hb), by rw [← ea, ← eb]; exact e⟩) diff
    exact (e.ne (ea.trans eb.symm)).elim
  let B := fun i => {y | y ∈ M.bag i ∧ y ≠ x}
  have fix : ∀ i, ∀ a (ha : a ∈ M.bag i), a ≠ x → f i a ha = a := by
    intro i a ha an
    exact ((val i a ha).resolve_right (fun e => an e.1)).symm
  have conn : ∀ i, Linked G.Adj (B i) := by
    intro i P step a ha b hb pa
    let Q := fun z => ∀ h : z ∈ M.bag i, P (f i z h)
    have move : ∀ u ∈ M.bag i, ∀ v ∈ M.bag i, G.Adj u v → Q u → Q v := by
      intro u hu v hv e pu hv'
      by_cases eq : f i u hu = f i v hv'
      · exact eq ▸ pu hu
      exact step _ ⟨mf i u hu,ne i u hu⟩ _ ⟨mf i v hv',ne i v hv'⟩ (edge i i u hu v hv' e eq) (pu hu)
    have qa : Q a := fun h => (fix i a h ha.2).symm ▸ pa
    have qb := M.connected i Q move a ha.1 b hb.1 qa hb.1
    rwa [fix i b hb.1 hb.2] at qb
  have join : ∀ {i j}, (⊤ : SimpleGraph (Fin k)).Adj i j →
      ∃ a ∈ B i, ∃ b ∈ B j, G.Adj a b := by
    intro i j e
    obtain ⟨a, ha, b, hb, ab⟩ := M.touch e
    have diff : f i a ha ≠ f j b hb :=
      fun eq => e.ne (M.unique (mf i a ha) (eq.symm ▸ mf j b hb : f i a ha ∈ M.bag j))
    exact ⟨_,⟨mf i a ha,ne i a ha⟩,_,⟨mf j b hb,ne j b hb⟩,edge i j a ha b hb ab diff⟩
  refine ⟨⟨B, alt, conn, fun a b => M.unique a.1 b.1, join⟩, ?_⟩
  exact fun i y hy => Finset.mem_erase.mpr ⟨hy.2,within i y hy.1⟩

theorem width_excludes [Fintype V] (hw : WidthAtMost G d) (large : d+1 < k) :
    Excludes G k := by
  classical
  obtain ⟨J, dec, le, peel⟩ := hw
  have sub : IsMinor G J := subgraph_minor id Function.injective_id (fun e => le e)
  apply exclusion_mono _ sub
  rintro ⟨M⟩
  have impossible : ∀ t : Finset V, ∀ N : Model (⊤ : SimpleGraph (Fin k)) J,
      (∀ i, ∀ x ∈ N.bag i, x ∈ t) → False := by
    intro t
    induction t using Finset.strongInductionOn with
    | _ t ih =>
      intro N within
      obtain ⟨z, hz⟩ := N.inhabited ⟨0, by omega⟩
      obtain ⟨x,hx,l,cl⟩ := peel t ⟨z,within _ _ hz⟩
      obtain ⟨N',within'⟩ := remove_simplicial N within x (by omega) cl
      exact ih _ (Finset.erase_ssubset hx) N' within'
  exact impossible Finset.univ M (fun _ _ _ => Finset.mem_univ _)

theorem width_five [Fintype V] (hw : WidthAtMost G 5) : Excludes G 7 ∧ G.Colorable 6 :=
  ⟨width_excludes hw (by decide), width_colors hw⟩

theorem width_two [Fintype V] (hw : WidthAtMost G 2) :
    Excludes G 4 ∧ Excludes G 7 ∧ G.Colorable 3 :=
  ⟨width_excludes hw (by decide), width_excludes hw (by decide), width_colors hw⟩

end HadwigerSevenColoringAndMinorSystems
