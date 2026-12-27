module

public import SymmetricTableauxAndCodingBounds.SymHookBranch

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

theorem empty_tableau (hd : D.card = 0) :
    Fintype.card (Standard D 0) = 1 := by
  have z : D.rowLen = 0 := by
    funext i
    exact Nat.eq_zero_of_le_zero (((valid_rows D).row_le i).trans_eq ((size_rows D).trans hd))
  let S : SSYT D.rowLen 0 :=
    { step := fun _ => 0
      start := rfl
      grow := fun _ => valid_zero.strip
      stop := fun _ _ => z.symm }
  exact Fintype.card_eq_one_iff.mpr ⟨⟨S, fun i => Fin.elim0 i⟩,
    fun _ => Subtype.ext (SSYT.ext fun i hi => False.elim (Nat.not_lt_zero i hi))⟩

theorem gnw_rational (hd : D.card = n) :
    (Fintype.card (Standard D n) : ℚ) * product D = n.factorial := by
  induction n generalizing D with
  | zero =>
    have g : D.cells = ∅ := card_eq_zero.mp hd
    simp [empty_tableau hd, product, g]
  | succ n ih =>
    have hm : (∑ c : ↥(corners D), mass D c.val) = (D.card : ℚ) := by
      rw [← sum_subtype (corners D) (p := (· ∈ corners D)) (fun _ => Iff.rfl) (mass D),
        walk_mass]
    rw [branching_count, Nat.cast_sum, sum_mul]
    calc
      _ = ∑ c : ↥(corners D), mass D c.val * (n.factorial : ℚ) := by
        refine sum_congr rfl fun ⟨⟨u,v⟩,hc⟩ _ => ?_
        have he := erase_card hc
        rw [hook_ratio hc, mul_left_comm]
        exact congrArg (mass D (u,v) * ·) (ih (D := eraseCorner D (u,v) hc) (by omega))
      _ = _ := by rw [← sum_mul, hm, hd, Nat.factorial_succ, Nat.cast_mul]

/-- Greene–Nijenhuis–Wilf's hook-walk formula for all finite Young diagrams. -/
theorem gnw (D : YoungDiagram) :
    Fintype.card (Standard D D.card) * (∏ z ∈ D.cells, hook D z) = D.card.factorial := by
  change _ * product D = _
  exact_mod_cast gnw_rational (D := D) rfl

/-- The f used in Robinson–Schensted satisfies the hook-length formula. -/
theorem hook_length (b : Diagram n) :
    f b * product (chart b.property.1) = n.factorial := by
  have h := gnw_rational ((chart_size b.property.1).trans b.property.2)
  have e : Fintype.card (Standard (chart b.property.1) n) = f b := by
    have g : Standard (chart b.property.1) n = SYT b := by
      unfold Standard SYT
      rw [chart_rows]
    exact Fintype.card_congr (Equiv.cast g)
  rw [e] at h
  exact_mod_cast h

end SymmetricTableauxAndCodingBounds.Hooks
