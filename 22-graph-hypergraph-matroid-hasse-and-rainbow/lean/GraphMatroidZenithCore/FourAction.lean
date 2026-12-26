import GraphMatroidZenithCore.FourBase

namespace GraphMatroidZenith
open GraphMatroidApex Equiv

variable {F : Type*} [Field F]

def fTurnBoth (B : FBlock F) (p : FPerm) : FBlock F := fun i j => B (p i) (p j)
def fTranspose (B : FBlock F) : FBlock F := fun i j => B j i

set_option maxHeartbeats 10000000 in
theorem fEnd_turn (B D : FBlock F) (p : FPerm) :
    fEnd (fTurnBoth B p) (fTurnBoth D p) = fEnd B D := by
  induction p using Equiv.Perm.swap_induction_on' with
  | one => rfl
  | mul_swap p x y h ih =>
    rw [← ih]
    have he (X : FBlock F) :
        fEnd (fTurnBoth X (swap x y)) (fTurnBoth (fTurnBoth D p) (swap x y)) =
          fEnd X (fTurnBoth D p) := by
      generalize fTurnBoth D p = Y
      have hh (x y : Fin 4) (hne : x < y) :
          fEnd (fTurnBoth X (swap x y)) (fTurnBoth Y (swap x y)) = fEnd X Y := by
        fin_cases x <;> fin_cases y <;> first | (exfalso; revert hne; decide) |
          (simp [fEnd, fTurnBoth, endDet, Equiv.swap_apply_def]; ring)
      rcases lt_or_gt_of_ne h with h' | h'
      · exact hh _ _ h'
      · rw [Equiv.swap_comm]
        exact hh _ _ h'
    exact he (fTurnBoth B p)

variable [CharP F 2]

set_option maxHeartbeats 6000000 in
omit [CharP F 2] in
theorem fWt_turn (B : FBlock F) (p : FPerm) :
    fWt (fTurnBoth B p) = fWt B := by
  induction p using Equiv.Perm.swap_induction_on' with
  | one => rfl
  | mul_swap p x y h ih =>
    rw [← ih]
    change fWt (fTurnBoth (fTurnBoth B p) (swap x y)) = _
    generalize fTurnBoth B p = X
    fin_cases x <;> fin_cases y <;> simp [fWt, fTurnBoth, weight, Equiv.swap_apply_def] <;> ring

set_option maxHeartbeats 6000000 in
theorem fVol_move (B : FBlock F) (p : FPerm) :
    fVol (fMove B p) = fVol B := by
  induction p using Equiv.Perm.swap_induction_on' with
  | one => rfl
  | mul_swap p x y h ih =>
    rw [← ih]
    change fVol (fMove (fMove B p) (swap x y)) = _
    generalize fMove B p = X
    fin_cases x <;> fin_cases y <;> simp [fVol, fMove, volume, Equiv.swap_apply_def] <;> grind

set_option maxHeartbeats 6000000 in
theorem fVol_coord (B : FBlock F) (p : FPerm) :
    fVol (fCoord B p) = fVol B := by
  induction p using Equiv.Perm.swap_induction_on' with
  | one => rfl
  | mul_swap p x y h ih =>
    rw [← ih]
    change fVol (fCoord (fCoord B p) (swap x y)) = _
    generalize fCoord B p = X
    fin_cases x <;> fin_cases y <;> simp [fVol, fCoord, volume, Equiv.swap_apply_def] <;> grind

omit [CharP F 2] in
theorem fZeros_move (B : FBlock F) (p : FPerm) (h : fZeros B) : fZeros (fMove B p) :=
  fun q => h (p*q)

omit [CharP F 2] in
theorem fZeros_coord (B : FBlock F) (p : FPerm) (h : fZeros B) : fZeros (fCoord B p) := by
  intro q
  have e : fMove (fCoord B p) q = fTurnBoth (fMove B (q*p⁻¹)) p := by
    funext i j
    simp [fMove, fCoord, fTurnBoth]
  rw [e, fWt_turn, h]

theorem fGoal_move (B : FBlock F) (p : FPerm) (h : fGoal (fMove B p)) : fGoal B := by
  intro hv hz
  specialize h (by rwa [fVol_move]) (fZeros_move B p hz)
  exact ⟨h.1,fun S hS => h.2 S fun s u => hS (p*s) u⟩

theorem fGoal_coord (B : FBlock F) (p : FPerm) (h : fGoal (fCoord B p)) : fGoal B := by
  intro hv hz
  specialize h (by rwa [fVol_coord]) (fZeros_coord B p hz)
  refine ⟨h.1,fTransport B _ h.2 (fun D => fCoord D p) 1 one_ne_zero
    (fun D => by rw [fVol_coord,one_mul]) ?_⟩
  intro s u
  refine ⟨s*p⁻¹,u*p⁻¹,1,?_⟩
  intro D
  have e (X : FBlock F) (q : FPerm) :
      fMove (fCoord X p) q = fTurnBoth (fMove X (q*p⁻¹)) p := by
    funext i j
    simp [fMove, fCoord, fTurnBoth]
  rw [fGenerator, e, e, fEnd_turn, one_mul]
  rfl

omit [CharP F 2] in
theorem fVol_transpose (B : FBlock F) : fVol (fTranspose B) = fVol B := by
  unfold fVol fTranspose volume
  ring

omit [CharP F 2] in
theorem fWt_transpose (B : FBlock F) : fWt (fTranspose B) = fWt B := by
  unfold fWt fTranspose weight
  ring

omit [CharP F 2] in
theorem fZeros_transpose (B : FBlock F) (h : fZeros B) : fZeros (fTranspose B) := by
  intro p
  change fWt (fTranspose (fCoord B p)) = 0
  rw [fWt_transpose]
  exact fZeros_coord B p h 1

end GraphMatroidZenith
