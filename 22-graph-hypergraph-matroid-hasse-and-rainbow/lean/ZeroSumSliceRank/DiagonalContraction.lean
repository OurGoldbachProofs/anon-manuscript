module
public import ZeroSumSliceRank.BipartiteTerms

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

open Finset
namespace ZeroSumSliceRank

variable {I A R J : Type*} [DecidableEq I] [CommRing R]

def PureDiagonal (s : Finset I) (d : Finset A) (f : (I → A) → R) : Prop :=
  ∀ x, (∀ i ∈ s, x i ∈ d) → (f x ≠ 0 ↔ ∀ i ∈ s, ∀ j ∈ s, x i = x j)

theorem PureDiagonal.fold {s : Finset I} {i : I} {d u : Finset A} {w : A → R}
    {f : (I → A) → R} (hf : PureDiagonal s d f) (hi : i ∈ s)
    (hs : 1 < s.card) (hu : u ⊆ d) (hw : ∀ a ∈ u, w a = 1) :
    PureDiagonal (s.erase i) u (foldAxis i d w f) := by
  intro x hx
  obtain ⟨k, hk, hki⟩ := exists_mem_ne hs i
  have hku := hx k (mem_erase.mpr ⟨hki, hk⟩)
  have valid (a : A) (ha : a ∈ d) : ∀ j ∈ s, Function.update x i a j ∈ d := by
    intro j hj
    by_cases h : j = i
    · simpa [h]
    rw [Function.update_of_ne h]
    exact hu (hx j (mem_erase.mpr ⟨h, hj⟩))
  unfold foldAxis
  rw [sum_eq_single_of_mem (x k) (hu hku), hw _ hku, one_mul, hf _ (valid _ (hu hku))]
  · constructor
    · intro eq a ha b hb
      obtain ⟨ha', ha⟩ := mem_erase.mp ha
      obtain ⟨hb', hb⟩ := mem_erase.mp hb
      simpa [ha', hb'] using eq a ha b hb
    intro eq
    have one (a : I) (ha : a ∈ s) : Function.update x i (x k) a = x k := by
      by_cases h : a = i
      · simp [h]
      rw [Function.update_of_ne h]
      exact eq a (mem_erase.mpr ⟨h, ha⟩) k (mem_erase.mpr ⟨hki, hk⟩)
    exact fun a ha b hb => (one a ha).trans (one b hb).symm
  intro a ha hne
  have zero : f (Function.update x i a) = 0 := by
    by_contra h
    have e := (hf _ (valid a ha)).mp h i hi k hk
    exact hne (by simpa [hki] using e)
  rw [zero, mul_zero]

theorem kill_slices (hc : ComparableDiv R) (i : I) (d : Finset A)
    (t : Finset J) (f : J → (I → A) → R) (ht : ∀ j ∈ t, Slice i (f j)) :
    ∃ u ⊆ d, ∃ w : A → R, d.card ≤ u.card + t.card ∧ (∀ a ∈ u, w a = 1) ∧
      ∀ j ∈ t, ∀ x, foldAxis i d w (f j) x = 0 := by
  classical
  unfold Slice at ht
  choose! g h hh he using ht
  obtain ⟨u, hu, w, hn, hw, hz⟩ := pivot_weights hc d t g
  refine ⟨u, hu, w, hn, hw, fun j hj x => ?_⟩
  simp only [foldAxis, he j hj, Function.update_self, hh j hj, ← mul_assoc, ← sum_mul,
    hz j hj, zero_mul]

/-- The diagonal lower bound applies to all bipartitions, including singleton cuts. -/
theorem partition_bound (hc : ComparableDiv R) (s : Finset I) (d : Finset A)
    (t : Finset J) (f : J → (I → A) → R)
    (ht : ∀ j ∈ t, Piece s (f j))
    (hd : PureDiagonal s d (fun x => ∑ j ∈ t, f j x)) : d.card ≤ t.card := by
  classical
  induction s using Finset.strongInductionOn generalizing t d f with
  | _ s ih =>
    rcases d.eq_empty_or_nonempty with he | ⟨a, ha⟩
    · simp [he]
    rcases t.eq_empty_or_nonempty with he | ⟨j, hj⟩
    · subst t
      have e := (hd (fun _ => a) (fun _ _ => ha)).mpr (fun _ _ _ _ => rfl)
      simp at e
    have hs := (ht j hj).arity
    obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < s.card)
    let P := fun j => Slice i (f j)
    obtain ⟨u, hu, w, hn, hw, hz⟩ := kill_slices hc i d (t.filter P) f
      (fun _ h => (mem_filter.mp h).2)
    let v := t.filter (fun j => ¬ P j)
    have same : foldAxis i d w (fun x => ∑ l ∈ t, f l x) =
        fun x => ∑ l ∈ v, foldAxis i d w (f l) x := by
      funext x
      unfold foldAxis at hz ⊢
      simp only [mul_sum]
      rw [sum_comm, ← sum_filter_add_sum_filter_not t P, sum_eq_zero (fun l hl => hz l hl x), zero_add]
    have hf := hd.fold hi hs hu hw
    rw [same] at hf
    have bound := ih _ (erase_ssubset hi) u v (fun l => foldAxis i d w (f l))
      (fun l hl => (ht l (mem_filter.mp hl).1).fold hi (mem_filter.mp hl).2 _ _) hf
    have count : (t.filter P).card + v.card = t.card := card_filter_add_card_filter_not P
    omega

theorem tao [Fintype I] (hI : 1 < Fintype.card I) (hc : ComparableDiv R)
    (d : Finset A) (t : Finset J) (f : J → (I → A) → R)
    (ht : ∀ j ∈ t, ∃ i, Slice i (f j))
    (hd : PureDiagonal univ d (fun x => ∑ j ∈ t, f j x)) : d.card ≤ t.card :=
  partition_bound hc _ _ _ f (fun j hj => (ht j hj).elim fun _ h => h.piece hI) hd

end ZeroSumSliceRank
