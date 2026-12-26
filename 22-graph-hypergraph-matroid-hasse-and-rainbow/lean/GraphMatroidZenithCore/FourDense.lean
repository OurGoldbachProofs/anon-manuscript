import GraphMatroidZenithCore.FourAction
import GraphMatroidZenithCore.FourDenseLine
import GraphMatroidZenithCore.FourDenseSum

namespace GraphMatroidZenith
open GraphMatroidApex Equiv

variable {F : Type*} [Field F] [CharP F 2]

def fOff (B : FBlock F) : Prop := ∀ i j, i ≠ j → B i j ≠ 0

theorem fY_zero (B : FBlock F) (hz : fZeros B) (ho : fOff B) : fYValue B = 0 := by
  let V := fValues 0 0 0 0 B
  have he : fLift V fDCode = B := fValues_D _ _ _ _ _
  have H := fConsequence_zero V (by rwa [he]) _ _ fDenseLine_check
  rw [fEval_times, fYCode_eval, he] at H
  have hn (i j : Fin 4) (h : i ≠ j) : fAtom V (fDCode i j) ≠ 0 := by
    change fLift V fDCode i j ≠ 0
    rw [he]
    exact ho i j h
  refine (mul_eq_zero.mp H).resolve_left ?_
  simp only [fRectangle, fAtom_mul]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hn 0 2 (by decide))
    (hn 0 3 (by decide)))
    (hn 1 2 (by decide)))
    (hn 1 3 (by decide)))
    (hn 2 0 (by decide)))
    (hn 2 1 (by decide)))
    (hn 3 0 (by decide)))
    (hn 3 1 (by decide))

theorem fY_zero_turn (B : FBlock F) (hz : fZeros B) (ho : fOff B) (i : Fin 24) :
    fEval (fValues 0 0 0 0 B) (fYCode (fTurn fDCode i)) = 0 := by
  rw [fYCode_eval]
  change fYValue (fTurnBoth (fLift (fValues 0 0 0 0 B) fDCode) (fPerm i)) = 0
  rw [fValues_D]
  suffices ∀ p : FPerm, fYValue (fTurnBoth B p) = 0 from this _
  intro p
  apply fY_zero
  · exact fZeros_move (fCoord B p) p (fZeros_coord B p hz)
  · exact fun j k hjk => ho _ _ (p.injective.ne hjk)

theorem fDense_vanish (B : FBlock F) (hz : fZeros B) (ho : fOff B) : fVol B = 0 := by
  have H := fConsequence_zero (fValues 0 0 0 0 B) (by rwa [fValues_D]) _ _ fDenseSum_check
  rw [fEval_append, fEval_append, fEval_append, fEval_cross, fVCode_eval, fY_zero_turn B hz ho,
    fY_zero_turn B hz ho, fYCode_eval, fValues_D, fY_zero B hz ho, add_zero, add_zero, add_zero] at H
  exact mul_self_eq_zero.mp H

def fSparse (B : FBlock F) : Prop :=
  ∃ i j k, j ≠ k ∧ B i j = 0 ∧ B i k = 0

omit [CharP F 2] in
theorem fDense_turn (B : FBlock F) (h : ¬fSparse B) (g : ¬fSparse (fTranspose B)) :
    ∃ p, fOff (fCoord B p) := by
  let Z := {z : Fin 4 × Fin 4 // B z.1 z.2 = 0}
  let x (z : Z) := z.val.1
  let y (z : Z) := z.val.2
  have hx : Function.Injective x := by
    intro a b he
    apply Subtype.ext
    refine Prod.ext he ?_
    by_contra hn
    have hr : B (x a) (y b) = 0 := by rw [he]; exact b.property
    exact h ⟨_, _, _, hn, a.property, hr⟩
  have hy : Function.Injective y := by
    intro a b he
    apply Subtype.ext
    refine Prod.ext ?_ he
    by_contra hn
    have hr : B (x b) (y a) = 0 := by rw [he]; exact b.property
    exact g ⟨_, _, _, hn, a.property, hr⟩
  obtain ⟨p,hp⟩ := Perm.exists_extending_pair x y hx hy
  refine ⟨p,fun i j hn he => hn (p.injective ?_)⟩
  exact hp ⟨(i,p j),he⟩

theorem fSparse_or (B : FBlock F) (hv : fVol B ≠ 0) (hz : fZeros B) :
    fSparse B ∨ fSparse (fTranspose B) := by
  by_contra! h
  obtain ⟨p,hp⟩ := fDense_turn B h.1 h.2
  exact hv ((fVol_coord B p).symm.trans (fDense_vanish _ (fZeros_coord B _ hz) hp))

end GraphMatroidZenith
