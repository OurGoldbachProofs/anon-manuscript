import AlonTarsiAndRotaBasisSystems.AtrOrderBase

/-!
# Distinct representatives preserve simultaneous exchange

For injections `x,y` on the slots, draw an arrow from `i` to `j` when `x i = y j`.
The partial permutation decomposes into cycles and paths. Match common entries
to themselves and pair each unmatched terminal with the start of its path.
Exchanging any subset of these pairs has the same range as switching entire
paths in the original slot ordering.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Atr.Order

variable {I J X : Type*}

def Path (x y : I → X) : I → I → Prop :=
  Relation.ReflTransGen (fun i j => x i = y j)

def Partner (x y : I → X) (i j : I) : Prop :=
  x i = y j ∨ (x i ∉ Set.range y ∧ y j ∉ Set.range x ∧ Path x y j i)

variable {x y : I → X} {i j k : I}

theorem Path.terminal (h : Path x y i j) (hi : x i ∉ Set.range y) : i = j :=
  h.cases_head.resolve_right (fun ⟨t, ht, _⟩ => hi ⟨t, ht.symm⟩)

theorem Path.initial (h : Path x y i j) (hj : y j ∉ Set.range x) : j = i :=
  h.cases_tail.resolve_right (fun ⟨t, _, ht⟩ => hj ⟨t, ht⟩)

theorem Path.unique (hy : Function.Injective y) (hi : x i ∉ Set.range y)
    (hj : x j ∉ Set.range y) (h : Path x y k i) (g : Path x y k j) : i = j := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Path.terminal g hi
  | @head a b hab _ ih =>
    rcases g.cases_head with rfl | ⟨c, hac, hc⟩
    · exact (hj ⟨b, hab.symm⟩).elim
    · have e : b = c := hy (hab.symm.trans hac)
      exact ih (e.symm ▸ hc)

theorem partner_exists [Finite I] (hy : Function.Injective y) (i : I) :
    ∃ j, Partner x y i j := by
  classical
  by_cases hi : x i ∈ Set.range y
  · obtain ⟨j, hj⟩ := hi
    exact ⟨j, Or.inl hj.symm⟩
  let T : Set I := {k | Path x y k i}
  have hiT : i ∈ T := Relation.ReflTransGen.refl
  by_contra hn
  have hall : ∀ k : T, ∃ l : T, x l = y k := by
    intro k
    have hk : y k ∈ Set.range x := by
      by_contra h
      exact hn ⟨k, Or.inr ⟨hi, h, k.property⟩⟩
    obtain ⟨l, hl⟩ := hk
    exact ⟨⟨l, Relation.ReflTransGen.head hl k.property⟩, hl⟩
  choose f hf using hall
  have hinj : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    apply hy
    rw [← hf a, ← hf b, h]
  obtain ⟨k, hk⟩ := Finite.injective_iff_surjective.mp hinj ⟨i, hiT⟩
  have h := hf k
  rw [hk] at h
  exact hi ⟨k, h.symm⟩

theorem partners [Finite I] (hx : Function.Injective x) (hy : Function.Injective y) :
    ∃ e : Equiv.Perm I, ∀ i, Partner x y i (e i) := by
  classical
  choose f hf using partner_exists (x := x) hy
  have hinj : Function.Injective f := by
    intro a b h
    have hb := hf b
    rw [← h] at hb
    rcases hf a with ha | ⟨ha, ha', pa⟩ <;> rcases hb with hb | ⟨hb, hb', pb⟩
    · exact hx (ha.trans hb.symm)
    · exact (hb' ⟨a, ha⟩).elim
    · exact (ha' ⟨b, hb⟩).elim
    · exact Path.unique hy ha hb pa pb
  exact ⟨Equiv.ofBijective f ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩, hf⟩

/-- All slots on a path with a selected, unmatched terminal. -/
def paths (x y : I → X) (s : Set I) : Set I :=
  {k | ∃ i ∈ s, x i ∉ Set.range y ∧ Path x y k i}

theorem along_arrow (hy : Function.Injective y) (s : Set I) (h : x i = y j) :
    i ∈ paths x y s ↔ j ∈ paths x y s := by
  constructor
  · rintro ⟨t, ht, hm, p⟩
    rcases p.cases_head with rfl | ⟨k, hk, hk'⟩
    · exact (hm ⟨j, h.symm⟩).elim
    · exact ⟨t, ht, hm, hy (hk.symm.trans h) ▸ hk'⟩
  · rintro ⟨t, ht, hm, p⟩
    exact ⟨t, ht, hm, Relation.ReflTransGen.head h p⟩

theorem paths_injective (hx : Function.Injective x) (hy : Function.Injective y) (s : Set I) :
    Function.Injective (mix x y (paths x y s)) := by
  intro a b hab
  by_cases ha : a ∈ paths x y s <;> by_cases hb : b ∈ paths x y s
  · rw [mix_in _ _ ha, mix_in _ _ hb] at hab
    exact hy hab
  · rw [mix_in _ _ ha, mix_out _ _ hb] at hab
    exact (hb ((along_arrow hy s hab.symm).mpr ha)).elim
  · rw [mix_out _ _ ha, mix_in _ _ hb] at hab
    exact (ha ((along_arrow hy s hab).mpr hb)).elim
  · rw [mix_out _ _ ha, mix_out _ _ hb] at hab
    exact hx hab

theorem path_range (hy : Function.Injective y) {e : Equiv.Perm I}
    (he : ∀ t, Partner x y t (e t)) (s : Set I) :
    Set.range (mix x (y ∘ e) s) = Set.range (mix x y (paths x y s)) := by
  have shared (t : I) (ht : x t ∈ Set.range y) : mix x (y ∘ e) s t = x t := by
    have hh := (he t).resolve_right (fun h => h.1 ht)
    by_cases h : t ∈ s
    · rw [mix_in _ _ h]
      exact hh.symm
    · exact mix_out _ _ h
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    rcases he t with h | ⟨ht, _, hp⟩
    · rw [shared t ⟨e t, h.symm⟩]
      by_cases ht : t ∈ paths x y s
      · exact ⟨e t, (mix_in x y ((along_arrow hy s h).mp ht)).trans h.symm⟩
      · exact ⟨t, mix_out x y ht⟩
    · by_cases hs : t ∈ s
      · rw [mix_in _ _ hs]
        exact ⟨e t, mix_in x y (s := paths x y s) ⟨t, hs, ht, hp⟩⟩
      · have hn : t ∉ paths x y s := by
          rintro ⟨u, hu, _, pu⟩
          exact hs ((pu.terminal ht).symm ▸ hu)
        exact ⟨t, (mix_out x y hn).trans (mix_out x (y ∘ e) hs).symm⟩
  · rintro ⟨t, rfl⟩
    by_cases h : t ∈ paths x y s
    · rw [mix_in _ _ h]
      obtain ⟨u, rfl⟩ := e.surjective t
      rcases he u with hu | ⟨hu, _, pu⟩
      · exact ⟨u, (shared u ⟨e u, hu.symm⟩).trans hu⟩
      · obtain ⟨a, ha, hm, pa⟩ := h
        have hs : u ∈ s := (pu.unique hy hu hm pa).symm ▸ ha
        exact ⟨u, mix_in x (y ∘ e) hs⟩
    · rw [mix_out _ _ h]
      by_cases ht : x t ∈ Set.range y
      · exact ⟨t, shared t ht⟩
      · have hn : t ∉ s := fun hs => h ⟨t, hs, ht, Relation.ReflTransGen.refl⟩
        exact ⟨t, mix_out x (y ∘ e) hn⟩

end Atr.Order
