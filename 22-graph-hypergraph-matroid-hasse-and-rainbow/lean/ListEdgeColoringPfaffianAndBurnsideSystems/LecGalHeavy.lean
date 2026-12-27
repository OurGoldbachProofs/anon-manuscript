import ListEdgeColoringPfaffianAndBurnsideSystems.LecGalTight

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec.Galvin

variable {E A B : Type} {L : E → A} {R : E → B} {s : Finset E}

variable [DecidableEq A] [DecidableEq B]

/-- Right neighbours whose degree does not fall below that of the left endpoint. -/
noncomputable def heavy (L : E → A) (R : E → B) (s : Finset E) (a : A) : Finset B :=
  ((star L s a).filter (fun e => (star L s a).card ≤ (star R s (R e)).card)).image R

omit [DecidableEq A] in
theorem mem_heavy {a : A} {b : B} :
    b ∈ heavy L R s a ↔
      (∃ e ∈ s, L e = a ∧ R e = b) ∧ (star L s a).card ≤ (star R s b).card := by
  constructor
  · intro h
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨he', hle⟩ := Finset.mem_filter.mp he
    obtain ⟨hes, hel⟩ := mem_star.mp he'
    exact ⟨⟨e, hes, hel, rfl⟩, hle⟩
  rintro ⟨⟨e, he, hl, rfl⟩, hle⟩
  exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨mem_star.mpr ⟨he, hl⟩, hle⟩, rfl⟩

omit [DecidableEq B] in
theorem count_stars (L : E → A) (s : Finset E) (t : Finset A) :
    ∑ a ∈ t, (star L s a).card = (s.filter fun e => L e ∈ t).card := by
  have eq (a : A) : star L s a = s.filter (fun e => L e = a) := by
    ext e
    rw [mem_star, Finset.mem_filter]
  simp_rw [eq]
  exact Finset.sum_card_fiberwise_eq_card_filter _ _ _

theorem full_heavy {f : ↥(s.image L) → B}
    (hi : Function.Injective f) (hm : ∀ a, f a ∈ heavy L R s a.val) :
    ∀ e ∈ s, R e ∈ (s.image L).attach.image f := by
  have hle : s.card ≤ (s.filter fun e => R e ∈ (s.image L).attach.image f).card := by
    have eq : s.filter (fun e => L e ∈ s.image L) = s :=
      Finset.filter_true_of_mem fun e he => Finset.mem_image_of_mem _ he
    calc
      _ = ∑ a ∈ s.image L, (star L s a).card := by rw [count_stars, eq]
      _ = ∑ a ∈ (s.image L).attach, (star L s a.val).card :=
        (Finset.sum_attach _ (fun a => (star L s a).card)).symm
      _ ≤ ∑ a ∈ (s.image L).attach, (star R s (f a)).card :=
        Finset.sum_le_sum fun a _ => (mem_heavy.mp (hm a)).2
      _ = ∑ b ∈ (s.image L).attach.image f, (star R s b).card :=
        by rw [Finset.sum_image hi.injOn]
      _ = _ := count_stars _ _ _
  have eq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hle
  intro e he
  have hmem : e ∈ s.filter (fun x => R x ∈ (s.image L).attach.image f) := by rw [eq]; exact he
  exact (Finset.mem_filter.mp hmem).2

/-- Strict Hall expansion everywhere would give an injection along heavy
edges. Counting the stars at its image would exhaust all edges, contradicting
strict expansion for the full set. -/
theorem heavy_deficit (L : E → A) (R : E → B) (hs : s.Nonempty) :
    ∃ t ⊆ s.image L, t.Nonempty ∧ (t.biUnion (heavy L R s)).card ≤ t.card := by
  by_contra! h
  have hh : ∀ t ⊆ s.image L, t.card ≤ (t.biUnion (heavy L R s)).card := by
    intro t ht
    by_cases hn : t.Nonempty
    · exact (h t ht hn).le
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty]
    exact Nat.zero_le _
  obtain ⟨f, hi, hm⟩ := hall_on hh
  have sub : (s.image L).biUnion (heavy L R s) ⊆ (s.image L).attach.image f := by
    intro b hb
    obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hb
    obtain ⟨e, he, _, rfl⟩ := (mem_heavy.mp ha).1
    exact full_heavy hi hm e he
  have hle := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ hi, Finset.card_attach] at hle
  exact (h _ (Finset.Subset.refl _) (hs.image _)).not_ge hle

end Lec.Galvin
