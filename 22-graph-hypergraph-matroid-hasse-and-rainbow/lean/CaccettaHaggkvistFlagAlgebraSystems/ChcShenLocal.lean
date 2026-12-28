import CaccettaHaggkvistFlagAlgebraSystems.ChcShenReduction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-! Shen's local estimate for each ordered arc.
A weak inequality covers the case of no common out-neighbor. -/

namespace Shen

variable {V : Type} {A : V → V → Prop} {s : Finset V} {d : ℕ} {c : ℝ}

noncomputable abbrev incoming (A : V → V → Prop) (s : Finset V) (x : V) : Finset V :=
  localOut (fun x y => A y x) s x

theorem pack {T U : Finset V} {w : V} (hu : Uniform A s d) (hw : w ∈ s)
    (ht : T ⊆ s) (hs : U ⊆ s) (hd : Disjoint T U) (ha : Disjoint (localOut A s w) U) :
    d + T.card + U.card ≤ s.card + (localOut A T w).card := by
  classical
  have h₁ := Finset.card_le_card (Finset.union_subset
    (Finset.union_subset (localOut_subset A s w) ht) hs)
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨ha, hd⟩)] at h₁
  have h₂ := Finset.card_union_add_card_inter (localOut A s w) T
  rw [hu w hw] at h₂
  have h₃ : localOut A s w ∩ T ⊆ localOut A T w := by
    intro z hz
    obtain ⟨h, h'⟩ := Finset.mem_inter.mp hz
    exact mem_localOut.mpr ⟨h', (mem_localOut.mp h).2⟩
  have h₄ := Finset.card_le_card h₃
  omega

theorem capacity {T U : Finset V} (hu : Uniform A s d) (hc : ThinBelow A s c)
    (ht : T ⊂ s) (hs : U ⊆ s) (hd : Disjoint T U)
    (ha : ∀ w ∈ T, Disjoint (localOut A s w) U)
    (hy : ∃ y ∈ s, Disjoint (localOut A s y) U) :
    (d : ℝ) + (1 - c) * T.card + U.card ≤ (s.card : ℝ) := by
  by_cases h : T.Nonempty
  · obtain ⟨w, hw, hw'⟩ := hc T ht h
    have h' : (d : ℝ) + T.card + U.card ≤ (s.card : ℝ) + (localOut A T w).card := by
      exact_mod_cast pack hu (ht.1 hw) ht.1 hs hd (ha w hw)
    linarith only [h', hw']
  · obtain ⟨y, hys, hy'⟩ := hy
    have h' : (d : ℝ) + T.card + U.card ≤ (s.card : ℝ) + (localOut A T y).card := by
      exact_mod_cast pack hu hys ht.1 hs hd hy'
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at h' ⊢
    simpa [localOut] using h'

variable [DecidableEq V]

theorem arc_bound (ho : Oriented A) (ht : ¬ Triangle A) (hu : Uniform A s d)
    (hc : ThinBelow A s c) {x y : V} (hx : x ∈ s) (hy : y ∈ localOut A s x) :
    ((incoming A s x).card : ℝ) + (incoming A s y).card + d +
      (1 - c) * (localOut A s x ∩ localOut A s y).card ≤
      (s.card : ℝ) + (incoming A s x ∩ incoming A s y).card := by
  obtain ⟨hy', he⟩ := mem_localOut.mp hy
  let T := localOut A s x ∩ localOut A s y
  let U := incoming A s x ∪ incoming A s y
  have ht' : T ⊂ s := by
    refine (Finset.ssubset_iff_of_subset
      (Finset.Subset.trans Finset.inter_subset_left (localOut_subset A s x))).mpr ?_
    exact ⟨x, hx, fun h => ho.loopless x (mem_localOut.mp (Finset.mem_inter.mp h).1).2⟩
  have hs : U ⊆ s := Finset.union_subset (localOut_subset _ _ _) (localOut_subset _ _ _)
  have hs' : Disjoint (localOut A s y) U := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hz'
    have a := (mem_localOut.mp hz).2
    rcases Finset.mem_union.mp hz' with h | h
    · exact ht ⟨x, y, z, he, a, (mem_localOut.mp h).2⟩
    · exact ho a (mem_localOut.mp h).2
  have hd : Disjoint T U := Disjoint.mono_left Finset.inter_subset_right hs'
  have ha : ∀ w ∈ T, Disjoint (localOut A s w) U := by
    intro w hw
    obtain ⟨hwx, hwy⟩ := Finset.mem_inter.mp hw
    refine Finset.disjoint_left.mpr ?_
    intro z hz hz'
    have a := (mem_localOut.mp hz).2
    rcases Finset.mem_union.mp hz' with h | h
    · exact ht ⟨x, w, z, (mem_localOut.mp hwx).2, a, (mem_localOut.mp h).2⟩
    · exact ht ⟨y, w, z, (mem_localOut.mp hwy).2, a, (mem_localOut.mp h).2⟩
  have h := capacity hu hc ht' hs hd ha ⟨y, hy', hs'⟩
  have hi : (U.card : ℝ) + (incoming A s x ∩ incoming A s y).card =
      ((incoming A s x).card : ℝ) + (incoming A s y).card := by
    exact_mod_cast Finset.card_union_add_card_inter (incoming A s x) (incoming A s y)
  unfold T at h
  linarith only [h, hi]

end Shen

end Chc
