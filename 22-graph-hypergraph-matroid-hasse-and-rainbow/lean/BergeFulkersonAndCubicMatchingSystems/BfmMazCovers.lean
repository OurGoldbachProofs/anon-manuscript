import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import BergeFulkersonAndCubicMatchingSystems.BfmMazRigidity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm.Maz

/-- Encoding the total edge multiplicities of any multiset of Petersen
matchings by the six nonnegative integer multiplicities of its rows. -/
def Realizes (x : Fin 15 → ℕ) (n : ℕ) : Prop :=
  ∃ y, mass y = n ∧ x = project y

theorem realizes_one {x : Fin 15 → ℕ} (h : PM petersen x) : Realizes x 1 := by
  obtain ⟨i, rfl⟩ := petersen_classify h
  exact ⟨basis i, (by fin_cases i <;> decide), rfl⟩

theorem project_add (a b : Fin 6 → ℕ) :
    project (fun i => a i + b i) = fun e => project a e + project b e := by
  funext e
  fin_cases e <;> exact Nat.add_add_add_comm _ _ _ _

theorem realizes_add {x y : Fin 15 → ℕ} {n m : ℕ}
    (hx : Realizes x n) (hy : Realizes y m) : Realizes (fun e => x e + y e) (n + m) := by
  obtain ⟨a, rfl, rfl⟩ := hx
  obtain ⟨b, rfl, rfl⟩ := hy
  refine ⟨fun i => a i + b i, ?_, (project_add a b).symm⟩
  simp only [mass]
  omega

theorem realizes_four (m : Fin 4 → Fin 15 → ℕ) (h : ∀ i, PM petersen (m i)) :
    Realizes (four m) 4 :=
  realizes_add (realizes_add (realizes_add (realizes_one (h 0))
    (realizes_one (h 1))) (realizes_one (h 2))) (realizes_one (h 3))

theorem realizes_five (m : Fin 5 → Fin 15 → ℕ) (h : ∀ i, PM petersen (m i)) :
    Realizes (five m) 5 :=
  realizes_add (realizes_four (fun i => m i.castSucc) (fun i => h i.castSucc))
    (realizes_one (h 4))

/-- The six labels form a complete graph, with an edge of the Petersen
graph representing every pair. Thus a cover omits at most one label. -/
theorem at_most_one_missing (y : Fin 6 → ℕ) (h : ∀ e, 1 ≤ project y e)
    (i j : Fin 6) (hne : i ≠ j) : 1 ≤ y i + y j := by
  let pairs : Fin 15 → Fin 6 × Fin 6 :=
    ![(0,1), (2,3), (0,4), (1,2), (3,4), (0,3), (0,2), (2,4),
      (1,4), (1,3), (2,5), (4,5), (1,5), (3,5), (0,5)]
  have hall : ∀ a b, a ≠ b → ∃ e, pairs e = (a,b) ∨ pairs e = (b,a) := by
    unfold pairs
    decide
  have hp : ∀ e, project y e = y (pairs e).1 + y (pairs e).2 := by
    intro e
    fin_cases e <;> rfl
  obtain ⟨e, he⟩ := hall i j hne
  have hh := h e
  rw [hp] at hh
  rcases he with hr | hr
  · rw [hr] at hh
    exact hh
  · rw [hr, Nat.add_comm] at hh
    exact hh

theorem cover_mass (y : Fin 6 → ℕ) (h : ∀ e, 1 ≤ project y e) : 5 ≤ mass y := by
  have ht := at_most_one_missing y h
  unfold mass
  have h01 := ht 0 1 (by decide)
  have h23 := ht 2 3 (by decide)
  have h04 := ht 0 4 (by decide)
  have h12 := ht 1 2 (by decide)
  have h34 := ht 3 4 (by decide)
  have h03 := ht 0 3 (by decide)
  have h02 := ht 0 2 (by decide)
  have h24 := ht 2 4 (by decide)
  have h14 := ht 1 4 (by decide)
  have h13 := ht 1 3 (by decide)
  have h25 := ht 2 5 (by decide)
  have h45 := ht 4 5 (by decide)
  have h15 := ht 1 5 (by decide)
  have h35 := ht 3 5 (by decide)
  have h05 := ht 0 5 (by decide)
  by_cases h₀ : y 0 = 0
  · omega
  by_cases h₁ : y 1 = 0
  · omega
  by_cases h₂ : y 2 = 0
  · omega
  by_cases h₃ : y 3 = 0 <;> omega

/-- For the distinguished spoke, the four other labels have total
multiplicity at least three. Therefore at most two rows hit the spoke. -/
theorem spoke_bound (m : Fin 5 → Fin 15 → ℕ) (h : ∀ i, PM petersen (m i))
    (hc : ∀ e, 1 ≤ five m e) : five m 14 ≤ 2 := by
  obtain ⟨y, hy, he⟩ := realizes_five m h
  rw [he] at hc ⊢
  have ht := at_most_one_missing y hc
  change y 0 + y 5 ≤ 2
  unfold mass at hy
  have h12 := ht 1 2 (by decide)
  have h13 := ht 1 3 (by decide)
  have h14 := ht 1 4 (by decide)
  have h23 := ht 2 3 (by decide)
  have h24 := ht 2 4 (by decide)
  have h34 := ht 3 4 (by decide)
  by_cases h₁ : y 1 = 0
  · omega
  by_cases h₂ : y 2 = 0 <;> omega

theorem petersen_no_four : ¬ FourCover petersen := by
  rintro ⟨m, hm, hc⟩
  obtain ⟨y, hy, he⟩ := realizes_four m hm
  rw [he] at hc
  have hh := cover_mass y hc
  omega

def coveredSize (m : Fin 4 → Fin 15 → ℕ) : ℕ :=
  (Finset.univ.filter fun e => 1 ≤ four m e).card

theorem petersen_upper (m : Fin 4 → Fin 15 → ℕ) (hm : ∀ i, PM petersen (m i)) :
    coveredSize m ≤ 14 := by
  have hn : ¬ ∀ e, 1 ≤ four m e := fun h => petersen_no_four ⟨m, hm, h⟩
  obtain ⟨e, he⟩ := not_forall.mp hn
  have hh : coveredSize m < (Finset.univ : Finset (Fin 15)).card :=
    Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨e, Finset.mem_univ _, he⟩)
  rw [Finset.card_fin] at hh
  omega

theorem petersen_attained : ∃ m, (∀ i, PM petersen (m i)) ∧ coveredSize m = 14 := by
  exact ⟨fun i => pTable (Fin.castLE (by decide : 4 ≤ 6) i),
    fun i => pTable_pm _, by decide⟩

theorem petersen_index_five : FiveCover petersen ∧ ¬ FourCover petersen :=
  ⟨petersen_five, petersen_no_four⟩

end Bfm.Maz
