import BergeFulkersonAndCubicMatchingSystems.BfmMazGraph

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm.Maz

/-! The two pentagons wind with steps one and two. Edge 14 is the distinguished spoke. -/

def pl : Fin 15 → Fin 10 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 1, 2, 3, 4]

def pr : Fin 15 → Fin 10 := ![1, 2, 3, 4, 0, 7, 8, 9, 5, 6, 5, 6, 7, 8, 9]

def ps : Fin 10 → Fin 15 × Fin 15 × Fin 15 :=
  ![(0, 4, 10), (0, 1, 11), (1, 2, 12), (2, 3, 13), (3, 4, 14),
    (5, 8, 10), (6, 9, 11), (5, 7, 12), (6, 8, 13), (7, 9, 14)]

def petersen : Graph (Fin 10) (Fin 15) where
  left := pl
  right := pr
  star := ps
  proper := by decide
  distinctAt := by unfold distinct; decide
  incident := by unfold occurs; decide

theorem petersen_simple : Simple petersen := by
  unfold Simple
  decide

/-- A pentagon stays monochromatic if at most one of its five
adjacency conditions is omitted. -/
theorem ring_equal (f : Fin 5 → Bool) (j : Fin 5 → Fin 16) (inj : Function.Injective j)
    (t : Fin 16) (h₀ : j 0 ≠ t → f 0 = f 1) (h₁ : j 1 ≠ t → f 1 = f 2)
    (h₂ : j 2 ≠ t → f 2 = f 3) (h₃ : j 3 ≠ t → f 3 = f 4) (h₄ : j 4 ≠ t → f 4 = f 0) :
    f 0 = f 1 ∧ f 0 = f 2 ∧ f 0 = f 3 ∧ f 0 = f 4 := by
  have ht : ∀ a b, j a = t → j b = t → a = b :=
    fun _ _ ha hb => inj (ha.trans hb.symm)
  grind

/-- Even after removing the distinguished spoke, deleting one
further edge cannot disconnect the Petersen block. -/
theorem inner_connected (f : Fin 10 → Bool) (t : Fin 16)
    (h : ∀ k : Fin 14, k.castSucc.castSucc ≠ t →
      f (pl k.castSucc) = f (pr k.castSucc)) : ∀ i, f i = f 0 := by
  have ho : f 0 = f 1 ∧ f 0 = f 2 ∧ f 0 = f 3 ∧ f 0 = f 4 :=
    ring_equal ![f 0, f 1, f 2, f 3, f 4] ![0, 1, 2, 3, 4]
      (by unfold Function.Injective; decide) t (h 0) (h 1) (h 2) (h 3) (h 4)
  have hi : f 5 = f 7 ∧ f 5 = f 9 ∧ f 5 = f 6 ∧ f 5 = f 8 :=
    ring_equal ![f 5, f 7, f 9, f 6, f 8] ![5, 7, 9, 6, 8]
      (by unfold Function.Injective; decide) t (h 5) (h 7) (h 9) (h 6) (h 8)
  have he : f 0 = f 5 := by
    by_cases h10 : (10 : Fin 16) = t
    · have hh : f 1 = f 6 := h 11 (by rw [← h10]; decide)
      exact (ho.1.trans hh).trans hi.2.2.1.symm
    · exact h 10 h10
  intro i
  fin_cases i
  · rfl
  · exact ho.1.symm
  · exact ho.2.1.symm
  · exact ho.2.2.1.symm
  · exact ho.2.2.2.symm
  · exact he.symm
  · exact (he.trans hi.2.2.1).symm
  · exact (he.trans hi.1).symm
  · exact (he.trans hi.2.2.2).symm
  · exact (he.trans hi.2.1).symm

theorem petersen_bridgeless : Bridgeless petersen := by
  intro e f hf
  have h := inner_connected f e.castSucc
    (fun k hk => hf k.castSucc (fun h => hk (congrArg Fin.castSucc h)))
  exact (h (pl e)).trans (h (pr e)).symm

/-- The incidences of the six 1-factors. Each row displays the two
matching labels containing one edge. -/
def project (y : Fin 6 → ℕ) : Fin 15 → ℕ :=
  ![y 0 + y 1, y 2 + y 3, y 0 + y 4, y 1 + y 2, y 3 + y 4,
    y 0 + y 3, y 0 + y 2, y 2 + y 4, y 1 + y 4, y 1 + y 3,
    y 2 + y 5, y 4 + y 5, y 1 + y 5, y 3 + y 5, y 0 + y 5]

def mass (y : Fin 6 → ℕ) : ℕ := y 0 + y 1 + y 2 + y 3 + y 4 + y 5

def basis (i j : Fin 6) : ℕ := if i = j then 1 else 0

def pTable (i : Fin 6) : Fin 15 → ℕ := project (basis i)

theorem pTable_pm : ∀ i, PM petersen (pTable i) := by
  unfold PM
  decide

theorem petersen_bf : BF petersen := by
  exact ⟨pTable, pTable_pm, by decide⟩

theorem petersen_five : FiveCover petersen := bf_to_five petersen_bf

end Bfm.Maz
