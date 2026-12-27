import BergeFulkersonAndCubicMatchingSystems.BfmMazPetersen

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm.Maz

/-- The split Petersen block has positions 14 and 15 for the two halves
of the old spoke. All ten degree equations are kept. -/
def splitStar : Fin 10 → Fin 16 × Fin 16 × Fin 16 :=
  ![(0, 4, 10), (0, 1, 11), (1, 2, 12), (2, 3, 13), (3, 4, 14),
    (5, 8, 10), (6, 9, 11), (5, 7, 12), (6, 8, 13), (7, 9, 15)]

def valid (x : Fin 16 → ℕ) : Prop := ∀ i, degree x (splitStar i) = 1

theorem parity (x : Fin 16 → ℕ) (h : valid x) : x 14 = x 15 := by
  have h0 : x 0 + x 4 + x 10 = 1 := h 0
  have h1 : x 0 + x 1 + x 11 = 1 := h 1
  have h2 : x 1 + x 2 + x 12 = 1 := h 2
  have h3 : x 2 + x 3 + x 13 = 1 := h 3
  have h4 : x 3 + x 4 + x 14 = 1 := h 4
  have h5 : x 5 + x 8 + x 10 = 1 := h 5
  have h6 : x 6 + x 9 + x 11 = 1 := h 6
  have h7 : x 5 + x 7 + x 12 = 1 := h 7
  have h8 : x 6 + x 8 + x 13 = 1 := h 8
  have h9 : x 7 + x 9 + x 15 = 1 := h 9
  have ht : 2 * (x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 +
    x 7 + x 8 + x 9 + x 10 + x 11 + x 12 + x 13) + x 14 + x 15 = 10 := by omega
  omega

theorem close_spoke (x : Fin 16 → ℕ) (h : valid x) :
    PM petersen (fun e => x e.castSucc) := by
  intro i
  fin_cases i
  · exact h 0
  · exact h 1
  · exact h 2
  · exact h 3
  · exact h 4
  · exact h 5
  · exact h 6
  · exact h 7
  · exact h 8
  · change x 7 + x 9 + x 14 = 1
    rw [parity x h]
    exact h 9

def equations (x : Fin 15 → ℕ) : Prop :=
  x 0 + x 4 + x 10 = 1 ∧
  x 0 + x 1 + x 11 = 1 ∧
  x 1 + x 2 + x 12 = 1 ∧
  x 2 + x 3 + x 13 = 1 ∧
  x 3 + x 4 + x 14 = 1 ∧
  x 5 + x 8 + x 10 = 1 ∧
  x 6 + x 9 + x 11 = 1 ∧
  x 5 + x 7 + x 12 = 1 ∧
  x 6 + x 8 + x 13 = 1 ∧
  x 7 + x 9 + x 14 = 1

theorem petersen_equations {x : Fin 15 → ℕ} (h : PM petersen x) : equations x :=
  ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7, h 8, h 9⟩

def outerEq (x y : Fin 15 → ℕ) : Prop :=
  x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = y 2 ∧ x 3 = y 3 ∧ x 4 = y 4

/- Once the outer ring is known, the spokes follow by unit degree.
The inner ring has odd length and its degree sequence pins the rest. -/
set_option maxHeartbeats 800000 in
theorem outer_injective {x y : Fin 15 → ℕ} (hx : PM petersen x)
    (hy : PM petersen y) (he : outerEq x y) : x = y := by
  have h₁ := petersen_equations hx
  have h₂ := petersen_equations hy
  unfold outerEq at he
  unfold equations at h₁ h₂
  funext i
  fin_cases i
  · change x 0 = y 0
    omega
  · change x 1 = y 1
    omega
  · change x 2 = y 2
    omega
  · change x 3 = y 3
    omega
  · change x 4 = y 4
    omega
  · change x 5 = y 5
    omega
  · change x 6 = y 6
    omega
  · change x 7 = y 7
    omega
  · change x 8 = y 8
    omega
  · change x 9 = y 9
    omega
  · change x 10 = y 10
    omega
  · change x 11 = y 11
    omega
  · change x 12 = y 12
    omega
  · change x 13 = y 13
    omega
  · change x 14 = y 14
    omega

/- All six possibilities arise by fixing the first two outer edges,
then testing one more outer edge. -/
set_option maxHeartbeats 800000 in
theorem petersen_classify {x : Fin 15 → ℕ} (h : PM petersen x) :
    ∃ i, x = pTable i := by
  have hh := petersen_equations h
  unfold equations at hh
  by_cases h₀ : x 0 = 1
  · by_cases h₂ : x 2 = 1
    · refine ⟨0, outer_injective h (pTable_pm 0) ?_⟩
      change x 0 = 1 ∧ x 1 = 0 ∧ x 2 = 1 ∧ x 3 = 0 ∧ x 4 = 0
      omega
    · refine ⟨1, outer_injective h (pTable_pm 1) ?_⟩
      change x 0 = 1 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 1 ∧ x 4 = 0
      omega
  by_cases h₁ : x 1 = 1
  · by_cases h₃ : x 3 = 1
    · refine ⟨2, outer_injective h (pTable_pm 2) ?_⟩
      change x 0 = 0 ∧ x 1 = 1 ∧ x 2 = 0 ∧ x 3 = 1 ∧ x 4 = 0
      omega
    · refine ⟨3, outer_injective h (pTable_pm 3) ?_⟩
      change x 0 = 0 ∧ x 1 = 1 ∧ x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 1
      omega
  by_cases h₂ : x 2 = 1
  · refine ⟨4, outer_injective h (pTable_pm 4) ?_⟩
    change x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 1 ∧ x 3 = 0 ∧ x 4 = 1
    omega
  · refine ⟨5, outer_injective h (pTable_pm 5) ?_⟩
    change x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 0
    omega

end Bfm.Maz
