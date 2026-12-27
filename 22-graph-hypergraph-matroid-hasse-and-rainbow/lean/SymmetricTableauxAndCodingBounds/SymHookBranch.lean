module

public import SymmetricTableauxAndCodingBounds.SymHookDiagram

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

noncomputable section

namespace SymmetricTableauxAndCodingBounds.Hooks

open Finset YoungDiagram Tableau
open scoped Classical

variable {D : YoungDiagram} {n : ℕ}

abbrev Standard (D : YoungDiagram) (n : ℕ) :=
  {T : SSYT D.rowLen n // ∀ i, T.content i = 1}

abbrev Branch (D : YoungDiagram) (n : ℕ) :=
  Σ c : ↥(corners D), Standard (eraseCorner D c.val c.property) n

def extend (b : Branch D n) : Standard D (n+1) := by
  let S := b.2.val
  let U : SSYT D.rowLen (n+1) :=
    { step := fun i => if i ≤ n then S.step i else D.rowLen
      start := by simp [S.start]
      grow := by
        intro i
        by_cases g : i < n
        · rw [ite_eq_left g.le, ite_eq_left (show i+1 ≤ n from g)]
          exact S.grow i
        by_cases e : i = n
        · subst i
          simp only [le_refl, ↓reduceIte, Nat.not_succ_le_self, S.stop _ le_rfl]
          exact erase_strip b.1.property
        rw [ite_eq_right (by omega : ¬i ≤ n), ite_eq_right (by omega : ¬i+1 ≤ n)]
        exact (valid_rows D).strip
      stop := fun i hi => ite_eq_right (by omega) }
  refine ⟨U,fun i => ?_⟩
  by_cases g : i.val < n
  · simpa [SSYT.content, U, g.le, show i.val+1 ≤ n from g, S] using b.2.property ⟨i,g⟩
  have e : i.val = n := by omega
  simp only [SSYT.content, U, e, Nat.not_succ_le_self, ↓reduceIte, le_refl, S.stop _ le_rfl,
    size_rows]
  have := erase_card b.1.property
  omega

lemma extend_step (b : Branch D n) {i : ℕ} (hi : i ≤ n) :
    (extend b).val.step i = b.2.val.step i := ite_eq_left hi

lemma extend_shape (b : Branch D n) :
    (extend b).val.step n = (eraseCorner D b.1.val b.1.property).rowLen := by
  rw [extend_step _ le_rfl, b.2.val.stop _ le_rfl]

lemma extend_injective : Function.Injective (extend (D := D) (n := n)) := by
  rintro ⟨b,S⟩ ⟨c,T⟩ h
  have he := congrArg (fun U : Standard D (n+1) => U.val.step n) h
  rw [extend_shape, extend_shape] at he
  have e : b = c := Subtype.ext (erase_injective b.property c.property he)
  subst c
  suffices S = T by rw [this]
  apply Subtype.ext
  apply SSYT.ext
  intro i hi
  have g := congrArg (fun U : Standard D (n+1) => U.val.step i) h
  rw [extend_step _ hi.le, extend_step _ hi.le] at g
  exact g

lemma extend_surjective : Function.Surjective (extend (D := D) (n := n)) := by
  intro T
  let E := chart (T.val.valid n)
  have sub : E.cells ⊆ D.cells := by
    rintro ⟨i,j⟩ g
    exact mem_iff_lt_rowLen.mpr (lt_of_lt_of_le ((mem_boxes (T.val.valid n)).mp g)
      (T.val.le n i))
  have he : E.card+1 = D.card := by
    have h := T.property (Fin.last n)
    simp only [SSYT.content, Fin.val_last, T.val.stop _ le_rfl, size_rows] at h
    rw [show E.card = size (T.val.step n) from chart_size _]
    omega
  obtain ⟨c,hc,h⟩ := last_corner sub he
  have en : T.val.step n = (eraseCorner D c hc).rowLen := by
    rw [← h]
    exact (chart_rows _).symm
  let S : SSYT (eraseCorner D c hc).rowLen n :=
    { step := fun i => T.val.step (min i n)
      start := by simp [T.val.start]
      grow := by
        intro i
        by_cases hi : i < n
        · rw [min_eq_left hi.le, min_eq_left hi]
          exact T.val.grow i
        rw [min_eq_right (by omega : n ≤ i), min_eq_right (by omega : n ≤ i+1)]
        exact (T.val.valid n).strip
      stop := by intro i hi; rw [min_eq_right hi, en] }
  have hs (i : Fin n) : S.content i = 1 := by
    simpa only [SSYT.content, S, min_eq_left (show i.val+1 ≤ n from i.isLt), min_eq_left i.isLt.le, Fin.val_castSucc]
      using T.property i.castSucc
  refine ⟨⟨⟨c,hc⟩,S,hs⟩,Subtype.ext (SSYT.ext ?_)⟩
  intro i hi
  rw [extend_step _ (Nat.le_of_lt_succ hi)]
  exact congrArg T.val.step (min_eq_left (Nat.le_of_lt_succ hi))

def branching (D : YoungDiagram) (n : ℕ) : Branch D n ≃ Standard D (n+1) :=
  Equiv.ofBijective extend ⟨extend_injective,extend_surjective⟩

theorem branching_count (D : YoungDiagram) (n : ℕ) :
    Fintype.card (Standard D (n+1)) =
    ∑ c : ↥(corners D), Fintype.card (Standard (eraseCorner D c.val c.property) n) := by
  rw [← Fintype.card_congr (branching D n)]
  exact Fintype.card_sigma

end SymmetricTableauxAndCodingBounds.Hooks
