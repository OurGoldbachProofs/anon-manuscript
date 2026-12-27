module
public import ZeroSumSliceRank.PivotWeights

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

open Finset
namespace ZeroSumSliceRank

variable {I A R : Type*} [DecidableEq I] [CommRing R]

def Reads (s : Finset I) (f : (I → A) → R) : Prop :=
  ∀ x y, (∀ i ∈ s, x i = y i) → f x = f y

def Piece (s : Finset I) (f : (I → A) → R) : Prop :=
  ∃ l r : Finset I, l.Nonempty ∧ r.Nonempty ∧ Disjoint l r ∧ l ∪ r = s ∧
    ∃ g h, Reads l g ∧ Reads r h ∧ ∀ x, f x = g x * h x

def Slice (i : I) (f : (I → A) → R) : Prop :=
  ∃ (g : A → R) (h : (I → A) → R),
    (∀ x a, h (Function.update x i a) = h x) ∧ ∀ x, f x = g (x i) * h x

def foldAxis (i : I) (d : Finset A) (w : A → R) (f : (I → A) → R) (x : I → A) : R :=
  ∑ a ∈ d, w a * f (Function.update x i a)

theorem split_or_fold {l r : Finset I} {i : I} (hi : i ∈ l)
    (hr : r.Nonempty) (hd : Disjoint l r) {f g h : (I → A) → R}
    (hg : Reads l g) (hh : Reads r h) (hf : ∀ x, f x = g x * h x)
    (d : Finset A) (w : A → R) :
    Slice i f ∨ Piece ((l ∪ r).erase i) (foldAxis i d w f) := by
  have hn := disjoint_left.mp hd hi
  have hh' (x : I → A) (a : A) : h (Function.update x i a) = h x := by
    apply hh
    intro j hj
    exact Function.update_of_ne (by grind) _ _
  by_cases hl : (l.erase i).Nonempty
  · right
    refine ⟨l.erase i, r, hl, hr, hd.mono_left (erase_subset ..), ?_, foldAxis i d w g,
      h, ?_, hh, ?_⟩
    · rw [erase_union_distrib, erase_eq_of_notMem hn]
    · intro x y he
      apply sum_congr rfl
      intro a _
      apply congrArg (w a * ·)
      apply hg
      intro j hj
      by_cases e : j = i
      · simp [e]
      simpa [e] using he j (mem_erase.mpr ⟨e, hj⟩)
    intro x
    simp only [foldAxis, hf, hh', sum_mul, mul_assoc]
  left
  refine ⟨fun a => g (fun _ => a), h, hh', fun x => ?_⟩
  rw [hf]
  congr 1
  apply hg
  intro j hj
  have : j = i := by
    by_contra e
    exact hl ⟨j, mem_erase.mpr ⟨e, hj⟩⟩
  rw [this]

theorem Piece.fold {s : Finset I} {i : I} {f : (I → A) → R}
    (hf : Piece s f) (hi : i ∈ s) (h : ¬Slice i f) (d : Finset A) (w : A → R) :
    Piece (s.erase i) (foldAxis i d w f) := by
  obtain ⟨l, r, hl, hr, hd, rfl, g, u, hg, hu, he⟩ := hf
  rcases mem_union.mp hi with a | a
  · exact (split_or_fold a hr hd hg hu he d w).resolve_left h
  rw [union_comm]
  exact (split_or_fold a hl hd.symm hu hg (fun x => (he x).trans (mul_comm ..)) d w).resolve_left h

theorem Piece.arity {s : Finset I} {f : (I → A) → R} (hf : Piece s f) : 1 < s.card := by
  obtain ⟨l, r, ⟨i, hi⟩, ⟨j, hj⟩, hd, rfl, _⟩ := hf
  exact one_lt_card.mpr ⟨i, mem_union_left _ hi, j, mem_union_right _ hj,
    fun h => disjoint_left.mp hd hi (h.symm ▸ hj)⟩

theorem Slice.piece [Fintype I] (hI : 1 < Fintype.card I)
    {i : I} {f : (I → A) → R} (hf : Slice i f) : Piece univ f := by
  obtain ⟨g, u, hu, he⟩ := hf
  obtain ⟨j, hj, h⟩ := exists_mem_ne (s := univ) (by simpa) i
  refine ⟨{i}, univ.erase i, singleton_nonempty _, ⟨j, mem_erase.mpr ⟨h, hj⟩⟩,
    by simp, by simp, fun x => g (x i), u, ?_, ?_, he⟩
  · exact fun _ _ e => congrArg g (e i (mem_singleton_self _))
  intro x y e
  have eq : Function.update x i (y i) = y := by
    ext k
    by_cases a : k = i
    · simp [a]
    simpa [a] using e k (mem_erase.mpr ⟨a, mem_univ _⟩)
  exact (hu x (y i)).symm.trans (congrArg u eq)

end ZeroSumSliceRank
