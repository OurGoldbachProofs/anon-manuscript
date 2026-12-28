module

public import HadwigerSevenColoringAndMinorSystems.HscColor

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace HadwigerSevenColoringAndMinorSystems

variable {V : Type} {G : SimpleGraph V} {s t : Finset V} {k : ℕ}

theorem align_palette (f g : V → Fin k)
    (hf : Set.InjOn f (s : Set V)) (hg : Set.InjOn g (s : Set V)) :
    ∃ p : Equiv.Perm (Fin k), ∀ v ∈ s, p (g v) = f v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _, by simp⟩
  | @insert a s ha ih =>
    have inc : (s : Set V) ⊆ (↑(insert a s) : Set V) :=
      fun _ h => Finset.mem_insert_of_mem h
    obtain ⟨p, hp⟩ := ih (hf.mono inc) (hg.mono inc)
    refine ⟨p.trans (Equiv.swap (p (g a)) (f a)), ?_⟩
    intro v hv
    change Equiv.swap _ _ (p (g v)) = f v
    rcases Finset.mem_insert.mp hv with h | h
    · subst v
      exact Equiv.swap_apply_left _ _
    have ne : v ≠ a := fun e => ha (e ▸ h)
    have ai : a ∈ (↑(insert a s) : Set V) := Finset.mem_insert_self _ _
    have x : p (g v) ≠ p (g a) := fun e => ne (hg (inc h) ai (p.injective e))
    have y : p (g v) ≠ f a := fun e => ne (hf (inc h) ai ((hp v h).symm.trans e))
    exact (Equiv.swap_apply_of_ne_of_ne x y).trans (hp v h)

def CoveredEdges (G : SimpleGraph V) (s t : Finset V) : Prop :=
  ∀ x ∈ s, ∀ y ∈ t, G.Adj x y → x ∈ t ∨ y ∈ s

def CompleteOn (G : SimpleGraph V) (s : Finset V) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → G.Adj x y

theorem palette_injective {c : V → Fin k} (hc : ProperOn G s c) (cl : CompleteOn G t)
    (sub : t ⊆ s) : Set.InjOn c (t : Set V) := by
  intro x hx y hy e
  exact Classical.byContradiction fun ne => hc x (sub hx) y (sub hy) (cl x hx y hy ne) e

variable [DecidableEq V]

theorem glue_clique (sep : CoveredEdges G s t) (cl : CompleteOn G (s ∩ t))
    (a : Paint G s k) (b : Paint G t k) : Paint G (s ∪ t) k := by
  obtain ⟨f, hf⟩ := a
  obtain ⟨g, hg⟩ := b
  obtain ⟨p, hp⟩ := align_palette f g (palette_injective hf cl Finset.inter_subset_left)
    (palette_injective hg cl Finset.inter_subset_right)
  let c := fun x => if x ∈ s then f x else p (g x)
  have hs : ∀ x ∈ s, c x = f x := fun _ h => ite_eq_left h
  have ht : ∀ x ∈ t, c x = p (g x) := by
    intro x hx
    by_cases h : x ∈ s
    · exact (hs x h).trans (hp x (Finset.mem_inter.mpr ⟨h, hx⟩)).symm
    exact ite_eq_right h
  refine ⟨c, ?_⟩
  intro x hx y hy e
  have sides : (x ∈ s ∧ y ∈ s) ∨ (x ∈ t ∧ y ∈ t) := by
    rcases Finset.mem_union.mp hx with xs | xt <;> rcases Finset.mem_union.mp hy with ys | yt
    · exact .inl ⟨xs, ys⟩
    · exact (sep x xs y yt e).elim (fun h => .inr ⟨h, yt⟩) (fun h => .inl ⟨xs, h⟩)
    · exact (sep y ys x xt e.symm).elim (fun h => .inr ⟨xt, h⟩) (fun h => .inl ⟨h, ys⟩)
    · exact .inr ⟨xt, yt⟩
  rcases sides with ⟨a, b⟩ | ⟨a, b⟩
  · rw [hs x a, hs y b]
    exact hf x a y b e
  rw [ht x a, ht y b]
  exact p.injective.ne (hg x a y b e)

theorem no_clique_cut (h : CriticalOn G (s ∪ t) k) (left : s ⊂ s ∪ t)
    (right : t ⊂ s ∪ t) (sep : CoveredEdges G s t) : ¬CompleteOn G (s ∩ t) :=
  fun cl => h.1 (glue_clique sep cl (h.2 s left) (h.2 t right))

theorem add_apices [Fintype V] {d : Finset V} {m : ℕ} (size : d.card ≤ m)
    (base : (G.induce (↑dᶜ : Set V)).Colorable k) : G.Colorable (k + m) := by
  obtain ⟨c⟩ := base
  have size' : Fintype.card ↥d ≤ Fintype.card (Fin m) := by simpa using size
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le size'
  let f : V → Fin (k + m) := fun x =>
    if h : x ∈ d then Fin.natAdd k (i ⟨x, h⟩)
    else Fin.castAdd m (c ⟨x, Finset.mem_compl.mpr h⟩)
  refine ⟨SimpleGraph.Coloring.mk f ?_⟩
  intro x y e eq
  by_cases a : x ∈ d <;> by_cases b : y ∈ d <;> simp only [f, a, b, ↓reduceDIte] at eq
  · have t : i ⟨x, a⟩ = i ⟨y, b⟩ := Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))
    exact e.ne (congrArg Subtype.val (i.injective t))
  · have t := congrArg Fin.val eq
    simp only [Fin.val_natAdd, Fin.val_castAdd] at t
    omega
  · have t := congrArg Fin.val eq
    simp only [Fin.val_natAdd, Fin.val_castAdd] at t
    omega
  · exact c.valid (v := ⟨x, Finset.mem_compl.mpr a⟩) (w := ⟨y, Finset.mem_compl.mpr b⟩)
      (SimpleGraph.induce_adj.mpr e) (Fin.ext (congrArg (@Fin.val (k + m)) eq))

theorem outside_minor [Fintype V] {d : Finset V} {r : ℕ}
    (M : Model (⊤ : SimpleGraph (Fin r)) G) (f : Fin k ↪ Fin r)
    (away : ∀ i x, x ∈ M.bag (f i) → x ∉ d) :
    IsMinor (⊤ : SimpleGraph (Fin k)) (G.induce (↑dᶜ : Set V)) := by
  let b := fun i => {x : ↥dᶜ | x.val ∈ M.bag (f i)}
  refine ⟨⟨b, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    obtain ⟨x, hx⟩ := M.inhabited (f i)
    exact ⟨⟨x, Finset.mem_compl.mpr (away i x hx)⟩, hx⟩
  · intro i P step x hx y hy px
    let Q := fun z => ∀ (h : z ∈ dᶜ), P ⟨z, h⟩
    have move : ∀ u ∈ M.bag (f i), ∀ v ∈ M.bag (f i), G.Adj u v → Q u → Q v := by
      intro u hu v hv e qu h
      have h' := Finset.mem_compl.mpr (away i u hu)
      exact step ⟨u, h'⟩ hu ⟨v, h⟩ hv (SimpleGraph.induce_adj.mpr e) (qu h')
    exact M.connected (f i) Q move x.val hx y.val hy (fun _ => px) y.property
  · intro i j x hi hj
    exact f.injective (M.unique hi hj)
  · intro i j e
    obtain ⟨x, hx, y, hy, xy⟩ := M.touch
      ((SimpleGraph.top_adj _ _).mpr (f.injective.ne e.ne))
    exact ⟨⟨x, Finset.mem_compl.mpr (away i x hx)⟩, hx,
      ⟨y, Finset.mem_compl.mpr (away j y hy)⟩, hy, SimpleGraph.induce_adj.mpr xy⟩

theorem apex_exclusion [Fintype V] {d : Finset V} {m : ℕ} (size : d.card ≤ m)
    (h : Excludes (G.induce (↑dᶜ : Set V)) k) : Excludes G (k + m) := by
  classical
  rintro ⟨M⟩
  let bad := Finset.univ.filter fun i => ∃ x ∈ M.bag i, x ∈ d
  have pick : ∀ i : ↥bad, ∃ x : ↥d, x.val ∈ M.bag i.val := by
    intro i
    obtain ⟨x, hx, xd⟩ := (Finset.mem_filter.mp i.property).2
    exact ⟨⟨x, xd⟩, hx⟩
  choose g hg using pick
  have inj : Function.Injective g := by
    intro i j e
    apply Subtype.ext
    exact M.unique (hg i) (by rw [e]; exact hg j : (g i).val ∈ M.bag j.val)
  have bound := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_coe, Fintype.card_coe] at bound
  have enough : Fintype.card (Fin k) ≤ Fintype.card ↥badᶜ := by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, Fintype.card_fin]
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le enough
  apply h
  apply outside_minor M (f.trans ⟨Subtype.val, Subtype.val_injective⟩)
  intro i x hx hd
  exact Finset.mem_compl.mp (f i).property (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, hd⟩)

def KThreeThree : SimpleGraph (Bool × Fin 3) where
  Adj x y := x.1 ≠ y.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

/-- Wagner's forbidden-minor description of finite planarity. -/
def Planar (G : SimpleGraph V) : Prop := Excludes G 5 ∧ ¬ IsMinor KThreeThree G

def FourColorTheorem : Prop :=
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W), Planar H → H.Colorable 4

theorem two_apex [Fintype V] (four : FourColorTheorem) {d : Finset V} (hd : d.card ≤ 2)
    (h : Planar (G.induce (↑dᶜ : Set V))) : Excludes G 7 ∧ G.Colorable 6 :=
  ⟨apex_exclusion hd h.1, add_apices hd (four _ _ h)⟩

end HadwigerSevenColoringAndMinorSystems
