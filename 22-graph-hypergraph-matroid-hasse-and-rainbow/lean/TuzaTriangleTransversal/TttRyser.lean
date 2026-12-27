import TuzaTriangleTransversal.TttDefect

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TuzaTriangleTransversal

variable {X E : Type} [DecidableEq X] [DecidableEq E]

omit [DecidableEq X] in
theorem representatives (T : Finset X) (g : X → E) :
    ∃ L ⊆ T, Set.InjOn g (↑L : Set X) ∧ L.card = (T.image g).card := by
  classical
  rcases T.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · exact ⟨∅,by simp,by simp,by simp⟩
  have : Nonempty X := ⟨x⟩
  have he : ∀ i ∈ T.image g, ∃ y ∈ T, g y = i := fun _ hi => Finset.mem_image.mp hi
  choose! f hf h using he
  refine ⟨(T.image g).image f,?_,?_,Finset.card_image_of_injOn ?_⟩
  · intro y hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    exact hf _ hi
  · intro a ha b hb eq
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
    exact congrArg f ((h _ hi).symm.trans (eq.trans (h _ hj)))
  · intro a ha b hb e
    exact (h _ ha).symm.trans ((congrArg g e).trans (h _ hb))

theorem bipartite_transversal (T : Finset X) (f g : X → E) (m : ℕ)
    (hm : ∀ L ⊆ T, Set.InjOn f (↑L : Set X) → Set.InjOn g (↑L : Set X) → L.card ≤ m) :
    ∃ D : Finset E, D.card ≤ m ∧ ∀ x ∈ T, f x ∈ D ∨ g x ∈ D := by
  obtain ⟨U,hu,h⟩ := deficient_palette T f (fun x => {g x}) (k := 1) (m := m)
    (by simp) (fun s hs hi => hm s (fun _ hx => hs.1 _ hx) hi (by
      intro x hx y hy eq
      by_contra hn
      exact Finset.disjoint_singleton.mp (hs.2 hx hy hn) eq))
  let R := T.filter (fun x => f x ∈ U)
  obtain ⟨L,hl,hi,he⟩ := representatives R g
  have hx := h L ⟨fun _ hy => Finset.mem_filter.mp (hl hy),fun x hx y hy hn =>
    Finset.disjoint_singleton.mpr (fun e => hn (hi hx hy e))⟩
  refine ⟨(T.image f \ U) ∪ (R.image g),?_,?_⟩
  · have hc := Finset.card_sdiff_of_subset hu
    have := Finset.card_union_le (T.image f \ U) (R.image g)
    omega
  · intro x hxt
    by_cases h' : f x ∈ U
    · exact .inr (Finset.mem_union_right _ (Finset.mem_image_of_mem g
        (show x ∈ R from Finset.mem_filter.mpr ⟨hxt,h'⟩)))
    · exact .inl (Finset.mem_union_left _ (Finset.mem_sdiff.mpr
        ⟨Finset.mem_image_of_mem f hxt,h'⟩))

variable {F : Family E}

theorem ryser_three (F : Family E) (f g h : Finset E → E)
    (ht : ∀ t ∈ F, t = {f t,g t,h t})
    (hc : ∀ t ∈ F, ∀ u ∈ F, f t ≠ g u ∧ f t ≠ h u ∧ g t ≠ h u) :
    tau F ≤ 2 * nu F := by
  let r := fun t => ({g t,h t} : Finset E)
  have hm : ∀ L, Simplex (· ∈ F) r L → Set.InjOn f (↑L : Set (Finset E)) → L.card ≤ nu F := by
    intro L hl hi
    have hs : L ⊆ F := fun _ hy => hl.1 _ hy
    apply pack_le hs
    intro x hx y hy hn
    change Disjoint x y
    have hd := hl.2 hx hy hn
    have hxy := hc x (hs hx) y (hs hy)
    have hyx := hc y (hs hy) x (hs hx)
    have ne : f x ≠ f y := fun e => hn (hi hx hy e)
    have ex : x = insert (f x) (r x) := ht x (hs hx)
    have ey : y = insert (f y) (r y) := ht y (hs hy)
    conv => arg 1; rw [ex]
    conv => arg 2; rw [ey]
    exact Finset.disjoint_insert_left.mpr ⟨by simp [r,ne,hxy.1,hxy.2.1],
      Finset.disjoint_insert_right.mpr ⟨by simp [r,hyx.1,hyx.2.1],hd⟩⟩
  obtain ⟨U,hu,hb⟩ := deficient_palette F f r (k := 2) (fun _ _ => Finset.card_le_two) hm
  let R := F.filter (fun x => f x ∈ U)
  let A := F.image f \ U
  have eA : A.card = (F.image f).card - U.card := Finset.card_sdiff_of_subset hu
  have hz := hb ∅ (by simp [Simplex])
  have hr : ∀ L ⊆ R, Set.InjOn g (↑L : Set (Finset E)) →
      Set.InjOn h (↑L : Set (Finset E)) → L.card ≤ 2 * nu F - A.card := by
    intro L hl ig ih
    have hp : Simplex (Palette (· ∈ F) f U) r L := by
      refine ⟨fun _ hy => Finset.mem_filter.mp (hl hy),?_⟩
      intro x hx y hy hn
      have hxy := hc x (Finset.mem_filter.mp (hl hx)).1 y (Finset.mem_filter.mp (hl hy)).1
      have hyx := hc y (Finset.mem_filter.mp (hl hy)).1 x (Finset.mem_filter.mp (hl hx)).1
      have ng : g x ≠ g y := fun e => hn (ig hx hy e)
      have nh : h x ≠ h y := fun e => hn (ih hx hy e)
      simp [r,ng.symm,nh.symm,hxy.2.2.symm,hyx.2.2]
    have := hb L hp
    omega
  obtain ⟨D,hd,hh⟩ := bipartite_transversal R g h _ hr
  have hit : Hits (A ∪ D) F := by
    intro t ht'
    have ht₀ := ht t ht'
    have mem : f t ∈ t ∧ g t ∈ t ∧ h t ∈ t := by
      have he : {f t,g t,h t} ⊆ t := ht₀.ge
      exact ⟨he (by simp),he (by simp),he (by simp)⟩
    apply Finset.not_disjoint_iff.mpr
    by_cases hf : f t ∈ U
    · rcases hh t (Finset.mem_filter.mpr ⟨ht',hf⟩) with h'|h'
      · exact ⟨_,mem.2.1,Finset.mem_union_right _ h'⟩
      · exact ⟨_,mem.2.2,Finset.mem_union_right _ h'⟩
    · exact ⟨_,mem.1,Finset.mem_union_left _ (Finset.mem_sdiff.mpr
        ⟨Finset.mem_image_of_mem f ht',hf⟩)⟩
  have := Finset.card_union_le A D
  exact (cover_le hit).trans (by omega)

theorem rainbow_tuza (F : Family E) (χ : E → Fin 3)
    (h : ∀ t ∈ F, t.card = 3 ∧ ∀ i, ∃ e ∈ t, χ e = i) : tau F ≤ 2 * nu F := by
  classical
  rcases F.eq_empty_or_nonempty with rfl|⟨t,ht⟩
  · exact (cover_le (show Hits (∅ : Finset E) ∅ by simp [Hits])).trans (by simp)
  have : Nonempty E := ⟨((h t ht).2 0).choose⟩
  choose! p hp he using (show ∀ s ∈ F, ∀ i, ∃ e ∈ s, χ e = i from fun s hs => (h s hs).2)
  apply ryser_three F (fun s => p s 0) (fun s => p s 1) (fun s => p s 2)
  · intro s hs
    have a := he s hs 0
    have b := he s hs 1
    have c := he s hs 2
    apply Eq.symm
    apply Finset.eq_of_subset_of_card_le
    · simp [Finset.insert_subset_iff,hp s hs]
    · rw [(h s hs).1]
      exact le_of_eq (Finset.card_eq_three.mpr ⟨p s 0,p s 1,p s 2,by grind,by grind,by grind,rfl⟩).symm
  · intro s hs u hu
    have a := he s hs 0
    have b := he s hs 1
    have c := he u hu 1
    have d := he u hu 2
    grind

end TuzaTriangleTransversal
