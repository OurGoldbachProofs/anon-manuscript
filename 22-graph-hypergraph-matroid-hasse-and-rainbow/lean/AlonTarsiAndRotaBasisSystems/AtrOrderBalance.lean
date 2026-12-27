import Mathlib.Combinatorics.Matroid.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Max

/-!
# Rebalancing labelled slots by simultaneous exchanges

A token `(i,j)` is copy `j` of colour `i`. The predicates on the output blocks may differ.
We only need an exchange ordering between two blocks if one repeats a colour omitted by
the other. To transfer one copy while preserving the colours already dealt with, take the
forward closure of one slot under the relation matching protected colours.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Atr.Order

variable {I J X : Type*}

/-- Switch the slots of two lists at the selected indices. -/
noncomputable def mix (x y : I → X) (s : Set I) : I → X := by
  classical
  exact fun k => if k ∈ s then y k else x k

theorem mix_in (x y : I → X) {s : Set I} {k : I} (h : k ∈ s) : mix x y s k = y k := by
  classical
  exact ite_eq_left h

theorem mix_out (x y : I → X) {s : Set I} {k : I} (h : k ∉ s) : mix x y s k = x k := by
  classical
  exact ite_eq_right h

/-- A protected transfer works even if protected colours occur with multiplicity. -/
theorem transfer (x y : I → I × J) (p : Finset I) {c : I} (hc : c ∉ p)
    {k l : I} (hne : l ≠ k) (hk : (x k).1 = c) (hl : (x l).1 = c)
    (hx : ∀ i ∈ p, ∃ t, (x t).1 = i) (hy : ∀ i ∈ p, ∃ t, (y t).1 = i) :
    ∃ s : Set I, (∀ i ∈ p, (∃ t, (mix x y s t).1 = i) ∧ (∃ t, (mix y x s t).1 = i)) ∧
      (mix x y s l).1 = c ∧ (mix y x s k).1 = c := by
  classical
  let R : I → I → Prop := fun a b => (x b).1 ∈ p ∧ (y a).1 = (x b).1
  let s : Set I := {a | Relation.ReflTransGen R k a}
  have hs : k ∈ s := Relation.ReflTransGen.refl
  have ht (t : I) (h : t ∈ s) (ht : t ≠ k) : ∃ u ∈ s, R u t :=
    (Relation.ReflTransGen.cases_tail h).resolve_left ht
  have hls : l ∉ s := by
    intro h
    obtain ⟨_, _, hp, _⟩ := ht l h hne
    exact hc (hl ▸ hp)
  refine ⟨s, ?_, by rw [mix_out x y hls, hl], by rw [mix_in y x hs, hk]⟩
  intro i hi
  obtain ⟨u, hu⟩ := hx i hi
  obtain ⟨v, hv⟩ := hy i hi
  constructor
  · by_cases h : u ∈ s
    · have huk : u ≠ k := by
        intro he
        exact hc ((hu.symm.trans ((congrArg (fun a => (x a).1) he).trans hk)) ▸ hi)
      obtain ⟨w, hw, _, he⟩ := ht u h huk
      exact ⟨w, by rw [mix_in x y hw, he, hu]⟩
    · exact ⟨u, by rw [mix_out x y h, hu]⟩
  · by_cases h : v ∈ s
    · have hus : u ∈ s := Relation.ReflTransGen.tail h ⟨hu.symm ▸ hi, hv.trans hu.symm⟩
      exact ⟨u, by rw [mix_in y x hus, hu]⟩
    · exact ⟨v, by rw [mix_out y x h, hv]⟩

/-- A packing is a list of blocks covering all tagged elements exactly once.
Surjectivity suffices because the two finite rectangles have the same size. -/
def Packed (P : J → (I → I × J) → Prop) (w : J → I → I × J) : Prop :=
  (∀ a, P a (w a)) ∧ ∀ z, ∃ a t, w a t = z

/-- A paired ordering for each relevant pair of blocks. -/
def Exchange (P : J → (I → I × J) → Prop) : Prop :=
  ∀ (a b : J) (x y : I → I × J), a ≠ b → P a x → P b y →
    (∀ t u, x t ≠ y u) →
    (∃ c k l, k ≠ l ∧ (x k).1 = c ∧ (x l).1 = c ∧ ¬ ∃ v, (y v).1 = c) →
    ∃ e : Equiv.Perm I, ∀ s : Set I, P a (mix x (y ∘ e) s) ∧ P b (mix (y ∘ e) x s)

variable [Fintype J]
variable {P : J → (I → I × J) → Prop} {w : J → I → I × J}

theorem Packed.unique [Fintype I] (h : Packed P w) {a b : J} {t u : I} (he : w a t = w b u) : a = b := by
  let f : J × I → I × J := fun z => w z.1 z.2
  have hf : Function.Bijective f := by
    refine (Fintype.bijective_iff_surjective_and_card f).mpr ⟨?_, by simp [Nat.mul_comm]⟩
    intro z
    obtain ⟨j, k, hk⟩ := h.2 z
    exact ⟨(j, k), hk⟩
  exact congrArg Prod.fst (hf.1 (a₁ := (a, t)) (a₂ := (b, u)) he)

theorem Packed.repeat_of_missing (h : Packed P w) {b : J} {c : I}
    (hb : ¬ ∃ t, (w b t).1 = c) :
    ∃ a k l, a ≠ b ∧ l ≠ k ∧ (w a k).1 = c ∧ (w a l).1 = c := by
  classical
  choose f g he using fun j => h.2 (c, j)
  have hn : ∀ j, f j ≠ b := by
    intro j hj
    exact hb ⟨g j, by rw [← hj, he]⟩
  have hni : ¬ Function.Injective f := by
    intro hf
    obtain ⟨j, hj⟩ := Finite.injective_iff_surjective.mp hf b
    exact hn j hj
  unfold Function.Injective at hni
  push Not at hni
  obtain ⟨i, j, hij, hne⟩ := hni
  refine ⟨f i, g i, g j, hn i, ?_, by rw [he], by rw [hij, he]⟩
  intro hg
  have hh := he i
  rw [hij, ← hg, he] at hh
  exact hne (congrArg Prod.snd hh.symm)

variable [Fintype I]

/-- Covers every protected colour in every block. -/
def Covers (p : Finset I) (w : J → I → I × J) : Prop :=
  ∀ j, ∀ i ∈ p, ∃ k, (w j k).1 = i

theorem improve (hP : Exchange P) (h : Packed P w) {p : Finset I} (hw : Covers p w)
    {b : J} {c : I} (hc : c ∉ p) (hb : ¬ ∃ t, (w b t).1 = c) :
    ∃ v, Packed P v ∧ Covers p v ∧ (∃ t, (v b t).1 = c) ∧
      ∀ j, (∃ t, (w j t).1 = c) → ∃ t, (v j t).1 = c := by
  classical
  obtain ⟨a, k, l, hab, hlk, hk, hl⟩ := h.repeat_of_missing hb
  obtain ⟨e, he⟩ := hP a b (w a) (w b) hab (h.1 a) (h.1 b)
    (fun _ _ hEq => hab (h.unique hEq)) ⟨c, k, l, hlk.symm, hk, hl, hb⟩
  have hy : ∀ i ∈ p, ∃ t, ((w b ∘ e) t).1 = i := by
    intro i hi
    obtain ⟨t, ht⟩ := hw b i hi
    exact ⟨e.symm t, by simpa using ht⟩
  obtain ⟨s, hs, hsx, hsy⟩ := transfer (w a) (w b ∘ e) p hc hlk hk hl (hw a) hy
  let v := fun j => if j = a then mix (w a) (w b ∘ e) s else
    if j = b then mix (w b ∘ e) (w a) s else w j
  have va : v a = mix (w a) (w b ∘ e) s := by simp [v]
  have vb : v b = mix (w b ∘ e) (w a) s := by simp [v, hab.symm]
  have vo (j : J) (hja : j ≠ a) (hjb : j ≠ b) : v j = w j := by simp [v, hja, hjb]
  refine ⟨v, ⟨?_, ?_⟩, ?_, ⟨k, by rw [vb, hsy]⟩, ?_⟩
  · intro j
    by_cases hja : j = a
    · rw [hja, va]
      exact (he s).1
    by_cases hjb : j = b
    · rw [hjb, vb]
      exact (he s).2
    rw [vo j hja hjb]
    exact h.1 j
  · intro z
    obtain ⟨j, t, ht⟩ := h.2 z
    by_cases hja : j = a
    · subst j
      by_cases hts : t ∈ s
      · exact ⟨b, t, by rw [vb, mix_in _ _ hts, ht]⟩
      · exact ⟨a, t, by rw [va, mix_out _ _ hts, ht]⟩
    by_cases hjb : j = b
    · subst j
      have hz : (w b ∘ e) (e.symm t) = z := by simpa using ht
      by_cases hts : e.symm t ∈ s
      · exact ⟨a, e.symm t, by rw [va, mix_in _ _ hts, hz]⟩
      · exact ⟨b, e.symm t, by rw [vb, mix_out _ _ hts, hz]⟩
    exact ⟨j, t, by rw [vo j hja hjb, ht]⟩
  · intro j i hi
    by_cases hja : j = a
    · rw [hja, va]
      exact (hs i hi).1
    by_cases hjb : j = b
    · rw [hjb, vb]
      exact (hs i hi).2
    rw [vo j hja hjb]
    exact hw j i hi
  · intro j hj
    by_cases hja : j = a
    · exact ⟨l, by rw [hja, va, hsx]⟩
    by_cases hjb : j = b
    · exact ⟨k, by rw [hjb, vb, hsy]⟩
    rw [vo j hja hjb]
    exact hj

theorem protect (hP : Exchange P) (h : Packed P w) (s : Finset I) :
    ∃ v, Packed P v ∧ Covers s v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨w, h, fun _ _ hi => (Finset.notMem_empty _ hi).elim⟩
  | @insert c p hc ih =>
    obtain ⟨w₀, h₀⟩ := ih
    let Q := fun v => Packed P v ∧ Covers p v
    let score := fun v : J → I → I × J => Finset.univ.filter (fun j => ∃ t, (v j t).1 = c)
    have hex : (Finset.univ.filter Q).Nonempty := ⟨w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₀⟩⟩
    obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image _ (fun v => (score v).card) hex
    obtain ⟨hpack, hp⟩ := (Finset.mem_filter.mp hv).2
    refine ⟨v, hpack, ?_⟩
    intro b i hi
    rcases Finset.mem_insert.mp hi with rfl | hmem
    · by_contra hb
      obtain ⟨u, hu, hup, hub, hus⟩ := improve hP hpack hp hc hb
      have hm := hmax u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hup⟩)
      have hsub : score v ⊆ score u := by
        intro j hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hus j (Finset.mem_filter.mp hj).2⟩
      apply (Nat.not_lt_of_ge hm)
      refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr ⟨b, ?_, ?_⟩)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hub⟩
      · exact fun hj => hb (Finset.mem_filter.mp hj).2
    · exact hp b i hmem

/-- Rectangular rebalancing, with labelled copies retained even when values coincide. -/
theorem balance (hP : Exchange P) (h : Packed P w)
    (hperm : ∀ j x, P j x → ∀ e : Equiv.Perm I, P j (x ∘ e)) :
    ∃ σ : I → Equiv.Perm J, ∀ j, P j (fun i => (i, σ i j)) := by
  classical
  obtain ⟨v, hv, hp⟩ := protect hP h Finset.univ
  choose slot hs using fun j i => hp j i (Finset.mem_univ _)
  let f := fun i j => (v j (slot j i)).2
  have hf (j : J) (i : I) : v j (slot j i) = (i, f i j) :=
    Prod.ext (hs j i) rfl
  have hfi (i : I) : Function.Injective (f i) := by
    intro a b hab
    exact hv.unique (t := slot a i) (u := slot b i) (by rw [hf, hf, hab])
  have hsi (j : J) : Function.Injective (slot j) := by
    intro i k hik
    exact (hs j i).symm.trans (by rw [hik, hs])
  refine ⟨fun i => Equiv.ofBijective (f i) ⟨hfi i, Finite.injective_iff_surjective.mp (hfi i)⟩, ?_⟩
  intro j
  let e := Equiv.ofBijective (slot j) ⟨hsi j, Finite.injective_iff_surjective.mp (hsi j)⟩
  have he : v j ∘ e = fun i => (i, f i j) := funext (hf j)
  have hh := hperm j (v j) (hv.1 j) e
  rw [he] at hh
  exact hh

end Atr.Order
