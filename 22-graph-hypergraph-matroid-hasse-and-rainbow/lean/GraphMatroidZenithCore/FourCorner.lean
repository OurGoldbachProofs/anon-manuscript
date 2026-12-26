import GraphMatroidZenithCore.FourAction
import GraphMatroidZenithCore.FourTape

namespace GraphMatroidZenith
open GraphMatroidApex Equiv

variable {F : Type*} [Field F] [CharP F 2]

def fPick (tr : Bool) (B : FBlock F) := if tr then fTranspose B else B
def fSide (tr : Bool) (B : FBlock F) : Prop :=
  fVol B ≠ 0 → fZeros B → (∃ t : F, t^2+t+1=0) ∧ fSpan (fPick tr B)

omit [CharP F 2] in
theorem fSide_iff (tr : Bool) (B : FBlock F) : fSide tr B ↔ fGoal (fPick tr B) := by
  cases tr
  · rfl
  · change _ ↔ fGoal (fTranspose B)
    unfold fGoal
    rw [fVol_transpose]
    exact ⟨fun h hv hz => h hv (fZeros_transpose _ hz),
      fun h hv hz => h hv (fZeros_transpose _ hz)⟩

theorem fSide_move (tr : Bool) (B : FBlock F) (p : FPerm)
    (h : fSide tr (fMove B p)) : fSide tr B := by
  rw [fSide_iff] at *
  cases tr
  · exact fGoal_move B p h
  · exact fGoal_coord (fTranspose B) p h

theorem fSide_coord (tr : Bool) (B : FBlock F) (p : FPerm)
    (h : fSide tr (fCoord B p)) : fSide tr B := by
  rw [fSide_iff] at *
  cases tr
  · exact fGoal_coord B p h
  · exact fGoal_move (fTranspose B) p h

omit [CharP F 2] in
theorem fSide_scale (tr : Bool) (B : FBlock F) (s : Quad F) (hs : ∀ i, s i ≠ 0)
    (h : fSide tr (fScale B s)) : fSide tr B := by
  rw [fSide_iff] at *
  cases tr
  · exact fGoal_scale B s hs h
  · exact fGoal_diag (fTranspose B) s hs h

omit [CharP F 2] in
theorem fSide_diag (tr : Bool) (B : FBlock F) (s : Quad F) (hs : ∀ i, s i ≠ 0)
    (h : fSide tr (fDiag B s)) : fSide tr B := by
  rw [fSide_iff] at *
  cases tr
  · exact fGoal_diag B s hs h
  · exact fGoal_scale (fTranspose B) s hs h

def fCorner (B : FBlock F) :=
  B 0 0 * B 1 1 * B 2 2 * B 3 3 + B 0 0 * B 1 1 * B 2 3 * B 3 2

def fShort (B : FBlock F) := B 0 2 = 0 ∧ B 0 3 = 0

def fThree (B : FBlock F) :=
  B 0 0 * B 1 1 * B 2 2 * B 3 3 = B 0 0 * B 1 2 * B 2 3 * B 3 1 ∧
  B 0 0 * B 1 1 * B 2 2 * B 3 3 = B 0 0 * B 1 3 * B 2 1 * B 3 2 ∧
  B 0 0 * B 1 1 * B 2 3 * B 3 2 = B 0 0 * B 1 2 * B 2 1 * B 3 3 ∧
  B 0 0 * B 1 1 * B 2 3 * B 3 2 = B 0 0 * B 1 3 * B 2 2 * B 3 1

theorem fThree_of (B : FBlock F) (h : fShort B) (hz : fZeros B) : fThree B := by
  have h₁ := hz (fPerm 13)
  have h₂ := hz (fPerm 18)
  have h₃ := hz (fPerm 19)
  have h₄ := hz (fPerm 12)
  have he : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
  simp [fWt,fMove,fPerm,fRow,weight,h.1,h.2,he] at h₁ h₂ h₃ h₄
  unfold fThree
  grind

omit [CharP F 2] in
theorem fShort_swap (B : FBlock F) (h : fShort B) :
    fShort (fCoord B (fPerm 6)) := h

theorem fCorner_sum (B : FBlock F) (h : fShort B) (hz : fZeros B) :
    fVol B = fCorner B + fCorner (fCoord B (fPerm 6)) := by
  have a := fThree_of B h hz
  have b := fThree_of _ (fShort_swap B h) (fZeros_coord B _ hz)
  unfold fThree at a b
  unfold fVol volume fCorner
  simp [fCoord, fPerm, fRow, h.1, h.2] at b ⊢
  grind

omit [CharP F 2] in
theorem fCorner_support (B : FBlock F) (h : fThree B) (hc : fCorner B ≠ 0) :
    B 0 0 ≠ 0 ∧ B 1 1 ≠ 0 ∧ B 1 2 ≠ 0 ∧ B 1 3 ≠ 0 ∧ B 2 1 ≠ 0 ∧ B 3 1 ≠ 0 := by
  let x := B 0 0 * B 1 1 * B 2 2 * B 3 3
  let y := B 0 0 * B 1 1 * B 2 3 * B 3 2
  have e : x^3 = y^3 := by
    rw [pow_succ,pow_two,pow_succ,pow_two]
    dsimp only [x,y]
    conv => lhs; lhs; lhs; rw [h.1]
    conv => lhs; lhs; rhs; rw [h.2.1]
    conv => rhs; lhs; lhs; rw [h.2.2.1]
    conv => rhs; lhs; rhs; rw [h.2.2.2]
    ring
  have hx : x ≠ 0 := by
    intro h₀
    have hy : y = 0 := by simpa [h₀] using e.symm
    exact hc (show x+y=0 from by rw [h₀,hy,add_zero])
  have hb := hx
  have hd := hx
  dsimp only [x] at hx hb hd
  rw [h.1] at hb
  rw [h.2.1] at hd
  simp only [ne_eq, mul_eq_zero, not_or] at hx hb hd
  exact ⟨hx.1.1.1,hx.1.1.2,hb.1.1.2,hd.1.1.2,hd.1.2,hb.2⟩

end GraphMatroidZenith
