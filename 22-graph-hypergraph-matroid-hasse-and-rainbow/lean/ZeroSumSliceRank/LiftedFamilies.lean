module
public import ZeroSumSliceRank.BinomialIncidence

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

open Finset
namespace ZeroSumSliceRank

variable {U V : Type*} [DecidableEq U] [DecidableEq V]

theorem sum_inter (A B : Finset U) (C D : Finset V) :
    A.disjSum C ∩ B.disjSum D = (A ∩ B).disjSum (C ∩ D) := by
  ext x
  cases x <;> simp

def squareLift (S : Finset U) :=
  (S ×ˢ S).disjSum ((univ : Finset (Fin 3)) ×ˢ S)

def squareCount (t : ℕ) := t*t + 3*t

omit [DecidableEq U] in
theorem square_size (S : Finset U) : (squareLift S).card = squareCount S.card := by
  simp [squareLift, squareCount]

theorem square_inter (S T : Finset U) :
    squareLift S ∩ squareLift T = squareLift (S ∩ T) := by
  simp [squareLift, sum_inter, product_inter_product]

def twoLift (a b : ℕ) (S : Finset U) :=
  (univ : Finset (Fin 5)).disjSum
    (((univ : Finset (Fin 3)) ×ˢ S.powersetCard a).disjSum
      ((univ : Finset (Fin 4)) ×ˢ S.powersetCard b))

def twoCount (a b t : ℕ) := 5 + (3 * t.choose a + 4 * t.choose b)

omit [DecidableEq U] in
theorem two_size (a b : ℕ) (S : Finset U) :
    (twoLift a b S).card = twoCount a b S.card := by
  simp [twoLift, twoCount, card_powersetCard]

theorem two_inter (a b : ℕ) (S T : Finset U) :
    twoLift a b S ∩ twoLift a b T = twoLift a b (S ∩ T) := by
  simp [twoLift, sum_inter, product_inter_product, powersetCard_inter]

def LiftWitness (n k : ℕ) (P : ℕ → Prop) (G : Finset V) : Prop :=
  ∃ F : Finset (Finset V), F.card = n.choose k ∧ (∀ X ∈ F, X ⊆ G) ∧
    (∀ X ∈ F, P X.card) ∧ ∀ X ∈ F, ∀ Y ∈ F, X ≠ Y → ¬ P (X ∩ Y).card

theorem lift_witness (S : Finset U) (k : ℕ) (P : ℕ → Prop) (f : Finset U → Finset V)
    (g : ℕ → ℕ) (hc : ∀ X, (f X).card = g X.card) (hi : ∀ X Y, f X ∩ f Y = f (X ∩ Y))
    (h : ∀ t ≤ k, P (g t) ↔ t = k) :
    LiftWitness S.card k P (f S) := by
  have diag (X) (hX : X ∈ S.powersetCard k) : P (f X).card := by
    rw [hc, (mem_powersetCard.mp hX).2]
    exact (h k le_rfl).mpr rfl
  have off (X) (hX : X ∈ S.powersetCard k) (Y) (hY : Y ∈ S.powersetCard k)
      (he : P (f X ∩ f Y).card) : X = Y := by
    rw [hi, hc] at he
    have hx := (mem_powersetCard.mp hX).2
    have hy := (mem_powersetCard.mp hY).2
    have lt : (X ∩ Y).card ≤ k := (card_le_card inter_subset_left).trans hx.le
    have e := (h _ lt).mp he
    exact (eq_of_subset_of_card_le inter_subset_left (hx.trans e.symm).le).symm.trans
      (eq_of_subset_of_card_le inter_subset_right (hy.trans e.symm).le)
  refine ⟨(S.powersetCard k).image f, ?_, ?_, ?_, ?_⟩
  · rw [card_image_of_injOn, card_powersetCard]
    intro X hX Y hY e
    apply off X hX Y hY
    rw [e, inter_self]
    exact diag _ hY
  · intro X hX
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hX
    rw [← inter_eq_left, hi, inter_eq_left.mpr (mem_powersetCard.mp ha).1]
  · exact forall_mem_image.mpr diag
  intro X hX Y hY hne hp
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hX
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hY
  exact hne (congrArg f (off a ha b hb hp))

def outsideThree (t : ℕ) : Prop := t % 9 ∉ ({0,1,4} : Finset ℕ)

theorem nine_family (S : Finset U) :
    LiftWitness S.card 7 outsideThree (squareLift S) := by
  apply lift_witness S 7 outsideThree _ squareCount square_size square_inter
  intro t ht
  interval_cases t <;> simp [outsideThree, squareCount]

theorem nine_excess : capCost (squareCount 1024) 3 < Nat.choose 1024 7 := by
  simp only [capCost, sum_range_succ, sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

end ZeroSumSliceRank
