import CaccettaHaggkvistFlagAlgebraSystems.ChcCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

namespace CSS

variable {V : Type} {A : V → V → Prop}

/-- A walk containing the same vertex at two different positions closes. -/
theorem return_short {f : ℕ → V} (hf : ∀ i, A (f i) (f (i+1)))
    {i j k : ℕ} (h : i < j) (hjk : j ≤ k) (he : f i = f j) : Short A k := by
  refine ⟨j - i, by omega, by omega, fun t => f (i+t), ?_, fun t _ => ?_⟩
  · dsimp
    rw [Nat.add_sub_of_le h.le, he]
  · exact hf (i+t)

/-- If every vertex in a nonempty set has a successor in that set, there
is a positive closed walk with length at most the size of the set. -/
theorem trapped_short {s : Finset V} (hs : s.Nonempty)
    (h : ∀ x ∈ s, ∃ y ∈ s, A x y) : Short A s.card := by
  classical
  obtain ⟨v,hv⟩ := hs
  have ht : ∀ x, ∃ y, x ∈ s → y ∈ s ∧ A x y := by
    intro x
    by_cases hx : x ∈ s
    · obtain ⟨y,hy,e⟩ := h x hx
      exact ⟨y,fun _ => ⟨hy,e⟩⟩
    · exact ⟨x,fun he => (hx he).elim⟩
  let g := fun x => Classical.choose (ht x)
  have hg : ∀ x ∈ s, g x ∈ s ∧ A x (g x) := fun x => Classical.choose_spec (ht x)
  let f := fun i => g^[i] v
  have hstep : ∀ i, f (i+1) = g (f i) := fun i => Function.iterate_succ_apply' g i v
  have hmem : ∀ i, f i ∈ s := by
    intro i
    induction i with
    | zero => exact hv
    | succ i ih => rw [hstep]; exact (hg _ ih).1
  have hed : ∀ i, A (f i) (f (i+1)) := by
    intro i
    rw [hstep]
    exact (hg _ (hmem i)).2
  have hc : s.card < (Finset.range (s.card+1)).card := by simp
  obtain ⟨i,hi,j,hj,hne,he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (f := f) hc fun x _ => hmem x
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact return_short hed hlt (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) he
  · exact return_short hed hgt (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) he.symm

theorem sink_of_no_return {s : Finset V} (hs : s.Nonempty) (hn : ¬ Short A s.card) :
    ∃ v ∈ s, ∀ x ∈ s, ¬ A v x := by
  classical
  by_contra h
  push Not at h
  exact hn (trapped_short hs h)

theorem ranking_of_no_return (s : Finset V) (hn : ∀ k, ¬ Short A k) :
    ∃ f : V → ℕ, ∀ x ∈ s, ∀ y ∈ s, A x y → f x < f y := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨v,hv,hsink⟩ := sink_of_no_return hs (hn _)
      obtain ⟨f,hf⟩ := ih _ (Finset.erase_ssubset hv)
      refine ⟨fun x => if x = v then s.sup f + 1 else f x, ?_⟩
      intro x hx y hy e
      have nx : x ≠ v := fun he => hsink y hy (he ▸ e)
      simp only [nx, ↓reduceIte]
      by_cases ny : y = v
      · simp only [ny, ↓reduceIte]
        exact Nat.lt_succ_of_le (Finset.le_sup hx)
      · simp only [ny, ↓reduceIte]
        exact hf _ (Finset.mem_erase.mpr ⟨nx,hx⟩) _ (Finset.mem_erase.mpr ⟨ny,hy⟩) e
    · exact ⟨fun _ => 0,fun x hx => (hs ⟨x,hx⟩).elim⟩

theorem no_return_of_ranking (f : V → ℕ) (h : ∀ x y, A x y → f x < f y)
    (k : ℕ) : ¬ Short A k := by
  rintro ⟨m,hm,_,g,hg,he⟩
  have hle : ∀ i, i ≤ m → f (g 0) + i ≤ f (g i) := by
    intro i
    induction i with
    | zero => intro; simp
    | succ i ih =>
      intro hi
      exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (h _ _ (he i hi)))
  have hbad := hle m (le_refl m)
  rw [hg] at hbad
  omega

end CSS

end Chc
