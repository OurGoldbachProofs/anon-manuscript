import GraphMatroidZenithCore.FourDense
import GraphMatroidZenithCore.FourNormal

namespace GraphMatroidZenith
open GraphMatroidApex GraphMatroidUltimate Equiv

theorem fPerm_enum (p : FPerm) : ∃ i, fPerm i = p := by
  have hrow : ∀ i j : Fin 24, (∀ k, fRow i k = fRow j k) → i = j := by decide +kernel
  have hb : Function.Bijective fPerm := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨fun i j h => hrow i j (fun k => DFunLike.congr_fun h k),
      by rw [Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]; decide⟩
  exact hb.surjective p

variable {F : Type*} [Field F]

theorem fZeros_iff (B : FBlock F) :
    fZeros B ↔ fourZeros (B 0) (B 1) (B 2) (B 3) := by
  constructor
  · intro h
    exact ⟨h (fPerm 0), h (fPerm 1), h (fPerm 2), h (fPerm 3),
      h (fPerm 4), h (fPerm 5), h (fPerm 6), h (fPerm 7),
      h (fPerm 8), h (fPerm 9), h (fPerm 10), h (fPerm 11),
      h (fPerm 12), h (fPerm 13), h (fPerm 14), h (fPerm 15),
      h (fPerm 16), h (fPerm 17), h (fPerm 18), h (fPerm 19),
      h (fPerm 20), h (fPerm 21), h (fPerm 22), h (fPerm 23)⟩
  intro h p
  obtain ⟨i,rfl⟩ := fPerm_enum p
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩ := h
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
  · exact h19
  · exact h20
  · exact h21
  · exact h22
  · exact h23

theorem fSparse_side [CharP F 2] (tr : Bool) (B : FBlock F) (h : fSparse B) :
    fSide tr B := by
  obtain ⟨i,j,k,hjk,hj,hk⟩ := h
  have hx : Function.Injective (fun b : Bool => if b then (2:Fin 4) else 3) := by
    intro a b
    cases a <;> cases b <;> decide
  have hy : Function.Injective (fun b : Bool => if b then j else k) := by
    intro a b
    cases a <;> cases b <;> simp [hjk,hjk.symm]
  obtain ⟨p,hp⟩ := Perm.exists_extending_pair _ _ hx hy
  have hp₂ : p 2 = j := hp true
  have hp₃ : p 3 = k := hp false
  apply fSide_move _ _ (swap 0 i)
  apply fSide_coord _ _ p
  apply fShort_side
  simp [fShort, fCoord, fMove, hp₂, hp₃, hj, hk]

theorem fZero_span [CharP F 2] (B : FBlock F) (hv : fVol B ≠ 0) (hz : fZeros B) :
    (∃ t : F, t^2+t+1=0) ∧ fSpan B := by
  rcases fSparse_or B hv hz with h | h
  · exact fSparse_side false B h hv hz
  · exact fSparse_side true (fTranspose B) h (by rwa [fVol_transpose]) (fZeros_transpose B hz)

theorem fPoly_span (B : FBlock F) (p : FPerm) (hw : fWt (fMove B p) ≠ 0) :
    fSpan B := by
  intro S hS
  apply fSpan_scale S hw
  have e : (fun D => fWt (fMove B p) * fVol D) =
      (fun D => evenSum (B (p 0)) (B (p 1)) (B (p 2)) (B (p 3))
        (D 0) (D 1) (D 2) (D 3)) := by
    funext D
    exact (evenIdentity _ _ _ _ _ _ _ _).symm
  rw [e]
  have h₀ := hS p (fPerm 0)
  have h1 := S.add_mem h₀ (hS p (fPerm 3))
  have h2 := S.add_mem h1 (hS p (fPerm 4))
  have h3 := S.add_mem h2 (hS p (fPerm 7))
  have h4 := S.add_mem h3 (hS p (fPerm 8))
  have h5 := S.add_mem h4 (hS p (fPerm 11))
  have h6 := S.add_mem h5 (hS p (fPerm 12))
  have h7 := S.add_mem h6 (hS p (fPerm 15))
  have h8 := S.add_mem h7 (hS p (fPerm 16))
  have h9 := S.add_mem h8 (hS p (fPerm 19))
  have h10 := S.add_mem h9 (hS p (fPerm 20))
  have h11 := S.add_mem h10 (hS p (fPerm 23))
  exact h11

theorem fOdd_free (B : FBlock F) (hv : fVol B ≠ 0)
    (h₂ : (2:F) ≠ 0) : ¬fZeros B := by
  intro h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩ := (fZeros_iff B).mp h
  have e := fourOdd h₂ (B 0) (B 1) (B 2) (B 3) (B 0) (B 1) (B 2) (B 3) hv hv
  simp [alternatingTotal, shortTotal, evenIdentity, *] at e

theorem fAll_span (B : FBlock F) (hv : fVol B ≠ 0) : fSpan B := by
  by_cases h : fZeros B
  · have h₂ : (2:F) = 0 := by
      by_contra hh
      exact fOdd_free B hv hh h
    let : CharP F 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa)
    exact (fZero_span B hv h).2
  obtain ⟨p,hp⟩ := not_forall.mp h
  exact fPoly_span B p hp

end GraphMatroidZenith
