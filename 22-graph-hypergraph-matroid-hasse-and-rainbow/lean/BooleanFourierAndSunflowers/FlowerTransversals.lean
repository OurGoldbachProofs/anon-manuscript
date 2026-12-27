module
public import BooleanFourierAndSunflowers.FlowerClassical

@[expose] public noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BooleanFourierAndSunflowers.Flower

open Finset
variable {α : Type*} [DecidableEq α]


variable {k m r : ℕ}

/-- One point in each of the k rows of a k by m grid. -/
def graphSet (f : Fin k → Fin m) :=
  univ.image (fun i => (i, f i))

@[simp] theorem mem_graphSet {f : Fin k → Fin m} {i : Fin k} {j : Fin m} :
    (i,j) ∈ graphSet f ↔ f i = j := by simp [graphSet]

theorem graphSet_injective : Function.Injective (graphSet (k := k) (m := m)) := by
  intro f g h
  funext i
  exact mem_graphSet.mp (by rw [h]; exact mem_graphSet.mpr rfl)

def transversals (k m : ℕ) := univ.image (graphSet (k := k) (m := m))

theorem transversals_card (k m : ℕ) : #(transversals k m) = m^k := by
  rw [transversals, card_image_of_injective _ graphSet_injective]
  simp

theorem transversals_uniform (k m : ℕ) : Uniform (transversals k m) k := by
  intro A ha
  obtain ⟨f,_,rfl⟩ := mem_image.mp ha
  have hinj : Function.Injective (fun i => (i, f i)) := fun _ _ he => congrArg Prod.fst he
  rw [graphSet, card_image_of_injective _ hinj, card_fin]

/-- A repeated value in a row must occur on every petal. -/
theorem transversals_free (k : ℕ) (hr : 2 ≤ r) :
    ¬ Sunflower (transversals k (r-1)) r := by
  rintro ⟨G,hG,hc,K,hK⟩
  have hex : ∀ A : G, ∃ f : Fin k → Fin (r-1), graphSet f = A.val := by
    intro A
    obtain ⟨f,_,he⟩ := mem_image.mp (hG A.property)
    exact ⟨f,he⟩
  choose row hrow using hex
  have hconst : ∀ i : Fin k, ∃ j, ∀ A : G, row A i = j := by
    intro i
    have hlt : Fintype.card (Fin (r-1)) < Fintype.card G := by
      rw [Fintype.card_fin,Fintype.card_coe,hc]
      omega
    obtain ⟨A,B,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun C => row C i) hlt
    have hi : (i,row A i) ∈ K := by
      rw [← hK _ A.property _ B.property (fun h => hne (Subtype.ext h)), ← hrow A, ← hrow B]
      exact mem_inter.mpr ⟨mem_graphSet.mpr rfl,mem_graphSet.mpr he.symm⟩
    refine ⟨row A i, ?_⟩
    intro C
    by_cases h : C.val = A.val
    · rw [Subtype.ext h]
    rw [← hK _ C.property _ A.property h, ← hrow C] at hi
    exact mem_graphSet.mp (mem_inter.mp hi).1
  have hs : #G ≤ 1 := by
    apply card_le_one.mpr
    intro A ha B hb
    have he : row ⟨A,ha⟩ = row ⟨B,hb⟩ := by
      funext i
      obtain ⟨_,hi⟩ := hconst i
      exact (hi _).trans (hi _).symm
    exact (hrow ⟨A,ha⟩).symm.trans ((congrArg graphSet he).trans (hrow ⟨B,hb⟩))
  omega

theorem lower_bound (k : ℕ) (hr : 2 ≤ r) :
    ∃ F : Finset (Finset (Fin k × Fin (r-1))),
      Uniform F k ∧ #F = (r-1)^k ∧ ¬ Sunflower F r :=
  ⟨transversals k (r-1), transversals_uniform _ _, transversals_card _ _, transversals_free _ hr⟩

theorem eight_transversals :
    Uniform (transversals 3 2) 3 ∧ #(transversals 3 2) = 8 ∧
      ¬ Sunflower (transversals 3 2) 3 :=
  ⟨transversals_uniform 3 2, transversals_card 3 2, transversals_free 3 (r := 3) (by decide)⟩

end BooleanFourierAndSunflowers.Flower
