import LogRankSignedRectangleAndTensorSystems.LrsCPrune

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

variable {X Y : Type}

-- Choose a basis from the actual retained rows. Exceptional sets can then be unioned
-- over an index type of cardinality bounded by the rank of the ambient matrix.
theorem rowTests [Fintype X] [Fintype Y] (M : Matrix X Y ℝ) (A : Finset X) :
    ∃ I : Type, ∃ _ : Fintype I, ∃ a : I → X, Fintype.card I ≤ M.rank ∧
      (∀ i, a i ∈ A) ∧ ∀ x ∈ A, M.row x ∈ Submodule.span ℝ (Set.range (M.row ∘ a)) := by
  classical
  let N := M.submatrix (fun x : A => x.val) id
  obtain ⟨I, f, hf, hs, hi⟩ := exists_linearIndependent' ℝ N.row
  have : Finite I := Finite.of_injective f hf
  let inst := Fintype.ofFinite I
  refine ⟨I, inst, fun i => (f i).val, ?_, fun i => (f i).property, ?_⟩
  · rw [← finrank_span_eq_card hi, hs, ← Matrix.rank_eq_finrank_span_row]
    exact Matrix.rank_submatrix_le M _ _
  · intro x hx
    change M.row x ∈ Submodule.span ℝ (Set.range (N.row ∘ f))
    rw [hs]
    exact Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩

theorem spanAgrees {I : Type} (f : I → Y → ℝ) {g : Y → ℝ}
    (hg : g ∈ Submodule.span ℝ (Set.range f)) {y z : Y} (h : ∀ i, f i y = f i z) :
    g y = g z := by
  induction hg using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨i, rfl⟩ := ha
    exact h i
  | zero => rfl
  | add a b _ _ ha hb => simp only [Pi.add_apply, ha, hb]
  | smul r a _ ha => simp only [Pi.smul_apply, ha]

theorem spanVanishes {I : Type} (f : I → Y → ℝ) {g : Y → ℝ}
    (hg : g ∈ Submodule.span ℝ (Set.range f)) {y : Y} (h : ∀ i, f i y = 0) :
    g y = 0 := by
  induction hg using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨i, rfl⟩ := ha
    exact h i
  | zero => rfl
  | add a b _ _ ha hb => simp only [Pi.add_apply, ha, hb, add_zero]
  | smul r a _ ha => simp only [Pi.smul_apply, ha, smul_zero]

noncomputable def errorSet [Fintype Y] (M : Matrix X Y ℝ) (c : ℝ) (x : X) : Finset Y :=
  Finset.univ.filter fun y => M x y ≠ c

theorem errorSet_correct [Fintype Y] {M : Matrix X Y ℝ} {c : ℝ} {x : X} {y : Y}
    (h : y ∉ errorSet M c x) : M x y = c := by
  by_contra hn
  exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hn⟩)

theorem sparseBasisRectangle [Fintype X] [Fintype Y] (M : Matrix X Y ℝ) (c : ℝ) {r : ℕ}
    (hr : M.rank ≤ r)
    (h : 4 * r * (∑ x, (errorSet M c x).card) ≤ Fintype.card X * Fintype.card Y) :
    ∃ A : Finset X, ∃ B : Finset Y,
      Fintype.card X ≤ 2 * A.card ∧ Fintype.card Y ≤ 2 * B.card ∧
      (∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ B, M x y = M x z) ∧
      (c = 0 → ∀ x ∈ A, ∀ y ∈ B, M x y = 0) := by
  obtain ⟨A, ha, hs⟩ := lightRows (fun x => (errorSet M c x).card) (2*r)
    (Fintype.card Y) (by linarith only [h])
  obtain ⟨I, inst, a, hi, hm, hb⟩ := rowTests M A
  obtain ⟨B, hB, hgood⟩ := residualColumns (fun i => errorSet M c (a i)) (hi.trans hr)
    (fun i => hs _ (hm i))
  have he : ∀ y ∈ B, ∀ i, M (a i) y = c :=
    fun y hy i => errorSet_correct (hgood y hy i)
  refine ⟨A, B, ha, hB, ?_, ?_⟩
  · intro x hx y hy z hz
    exact spanAgrees _ (hb x hx) (fun i => (he y hy i).trans (he z hz i).symm)
  · intro hc x hx y hy
    exact spanVanishes _ (hb x hx) (fun i => (he y hy i).trans hc)

end LogRankSignedRectangleAndTensorSystems
