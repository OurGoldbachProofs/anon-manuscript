module

public import SymmetricTableauxAndCodingBounds.SymHookLength
public import SymmetricTableauxAndCodingBounds.SymHookRows
public import SymmetricTableauxAndCodingBounds.SymPascalDet

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

noncomputable section

namespace SymmetricTableauxAndCodingBounds.Hooks

open Finset YoungDiagram Tableau
variable {m : ℕ} {D : YoungDiagram}

/-- Principal specialization, with m rows padded by zeros. -/
theorem padded_content {lam : Fin m → ℕ} (hl : Antitone lam) :
    Lattice.schur lam (fun _ : Fin m => (1 : ℚ)) *
      (∏ i, ∏ j ∈ range (lam i), (Lattice.hook lam i j : ℚ)) =
      ∏ i, ∏ j ∈ range (lam i), ((m + j - i.val : ℕ) : ℚ) := by
  have h : (∏ i : Fin m, (i.val.factorial : ℚ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun _ _ => by positivity
  apply mul_right_cancel₀ h
  rw [mul_right_comm, Lattice.schur_one_product hl, mul_comm, Lattice.hook_product hl,
    Lattice.content_product]

def padRows (D : YoungDiagram) (m : ℕ) (i : Fin m) := D.rowLen i

lemma finite_height (h : D.rowLen m = 0) {i j} (g : (i,j) ∈ D) : i < m := by
  have ht := mem_iff_lt_rowLen.mp g
  by_contra! l
  have := D.rowLen_anti m i l
  omega

lemma leg_count (h : D.rowLen m = 0) (i : Fin m) (j : ℕ) :
    #(univ.filter (fun t : Fin m => i < t ∧ j < D.rowLen t)) =
      D.colLen j - (i.val+1) := by
  rw [← Nat.card_Ico]
  refine card_bij (fun t _ => t.val) ?_ (fun _ _ _ _ e => Fin.ext e) ?_
  · intro t ht
    obtain ⟨l,r⟩ := (mem_filter.mp ht).2
    exact mem_Ico.mpr ⟨l,mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr r)⟩
  · intro t ht
    obtain ⟨l,r⟩ := mem_Ico.mp ht
    have g := mem_iff_lt_colLen.mpr r
    exact ⟨⟨t,finite_height h g⟩, mem_filter.mpr ⟨mem_univ _, l,mem_iff_lt_rowLen.mp g⟩,rfl⟩

lemma pad_hook (h : D.rowLen m = 0) (i : Fin m) {j : ℕ} (hj : j < D.rowLen i) :
    Lattice.hook (padRows D m) i j = hook D (i.val,j) := by
  unfold Lattice.hook padRows
  rw [leg_count h]
  simp only [hook,moves]
  omega

lemma cells_product (h : D.rowLen m = 0) (f : ℕ × ℕ → ℚ) :
    (∏ i : Fin m, ∏ j ∈ range (D.rowLen i), f (i.val,j)) = ∏ z ∈ D.cells, f z := by
  rw [prod_sigma']
  refine prod_bij (fun z _ => (z.1.val,z.2)) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun z hz => mem_iff_lt_rowLen.mpr (mem_range.mp (mem_sigma.mp hz).2)
  · rintro ⟨i,j⟩ _ ⟨u,v⟩ _ e
    simp only [Prod.mk.injEq] at e
    obtain rfl := Fin.ext e.1
    rw [e.2]
  · rintro ⟨i,j⟩ hz
    exact ⟨⟨⟨i,finite_height h hz⟩,j⟩,mem_sigma.mpr ⟨mem_univ _,
      mem_range.mpr (mem_iff_lt_rowLen.mp hz)⟩,rfl⟩

theorem specialized_content (h : D.rowLen m = 0) :
    Lattice.schur (padRows D m) (fun _ : Fin m => (1 : ℚ)) * product D =
      ∏ z ∈ D.cells, ((m + z.2 - z.1 : ℕ) : ℚ) := by
  have e : Antitone (padRows D m) := fun _ _ h => D.rowLen_anti _ _ h
  rw [product, Nat.cast_prod, ← cells_product h, ← cells_product h (fun z => ((m + z.2 - z.1 : ℕ) : ℚ))]
  have g : (∏ i : Fin m, ∏ j ∈ range (D.rowLen i), (hook D (i.val,j) : ℚ)) =
      ∏ i, ∏ j ∈ range (padRows D m i), (Lattice.hook (padRows D m) i j : ℚ) :=
    prod_congr rfl fun i _ => prod_congr rfl fun _ hj =>
      congrArg Nat.cast (pad_hook h i (mem_range.mp hj)).symm
  rw [g]
  exact padded_content e

lemma short_alphabet (T : SSYT D.rowLen m) : D.rowLen m = 0 := by
  have aux (n) : T.step n n = 0 := by
    induction n with
    | zero => simp [T.start]
    | succ n ih => exact Nat.eq_zero_of_le_zero ((T.grow n n).2.trans_eq ih)
  simpa only [T.stop m le_rfl] using aux m

theorem content_vanish (h : D.rowLen m ≠ 0) :
    Fintype.card (SSYT D.rowLen m) = 0 ∧ (∏ z ∈ D.cells, (m + z.2 - z.1)) = 0 := by
  refine ⟨Fintype.card_eq_zero_iff.mpr ⟨fun T => h (short_alphabet T)⟩,?_⟩
  exact prod_eq_zero (i := (m,0)) (mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h)) (by simp)

end SymmetricTableauxAndCodingBounds.Hooks
