import Mathlib
import DiagonalRamseyBookDescent.DrbBooks

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace DiagonalRamseyBookDescent

/-- Four rows and four columns, each split into two classes. -/
def blockEdge (i j : Fin 4) : Bool := (i.val < 2) == (j.val < 2)

def blockDegree (i : Fin 4) : ℕ :=
  ((blockEdge i 0).toNat + (blockEdge i 1).toNat) +
    (blockEdge i 2).toNat + (blockEdge i 3).toNat

def blockTotal (a b c d : Fin 4) : ℕ :=
  (blockEdge a c).toNat + (blockEdge a d).toNat +
  (blockEdge b c).toNat + (blockEdge b d).toNat

theorem regularRows :
    (∀ i : Fin 4, blockDegree i = 2) ∧
    (∀ i j : Fin 4, blockEdge i j = blockEdge j i) := by decide +kernel

theorem alternatingLoss :
    blockTotal 0 1 0 1 = 4 ∧ blockTotal 0 1 2 3 = 0 ∧
    (∀ i : Fin 4, (blockEdge i 0).toNat + (blockEdge i 1).toNat +
        (blockEdge i 2).toNat + (blockEdge i 3).toNat = 2) := by decide +kernel

theorem incompatibleTriples :
    (∀ i j k : Fin 4, blockEdge i j = true → blockEdge i k = true →
      (!blockEdge j k) = false) ∧
    (∀ j : Fin 4, (!blockEdge j 0).toNat + (!blockEdge j 1).toNat +
      (!blockEdge j 2).toNat + (!blockEdge j 3).toNat = 2) ∧
    blockEdge 0 0 = true := by decide +kernel

def mate (i : Fin 4) : Fin 4 := i+2

theorem noCommonPage :
    (∀ i : Fin 4, mate (mate i) = i ∧ mate i ≠ i) ∧
    (∀ i j : Fin 4, blockEdge i j = true → blockEdge (mate i) j = false) ∧
    (∀ j : Fin 4, blockEdge 0 j = blockEdge 1 j) := by decide +kernel

theorem noSimultaneousGain :
    (∀ a b : ℝ, a + b = 1 → ¬(1/2 < a ∧ 1/2 < b)) ∧
    (1/2:ℝ)^2 = ((1/2)^2+(1/2)^2)/2 ∧
    ((1/2:ℝ)^2 < ((0:ℝ)^2+1^2)/2) := by
  refine ⟨?_,by norm_num,by norm_num⟩
  rintro a b h ⟨ha,hb⟩
  linarith

theorem manyBluePivots {g : SmallColor} (hg : smallSym g) {X S T : Finset ℕ}
    {s t : ℕ} (hs : S ⊆ X) (ht : T ⊆ X) (cs : S.card = s) (ct : T.card = t)
    (ds : Disjoint S T)
    (a : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → g i j = false)
    (b : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → g i j = false)
    (cross : ∀ i ∈ S, ∀ j ∈ T, g i j = false) :
    smallClique g false X (s+t) := by
  refine ⟨S ∪ T,Finset.union_subset hs ht,by rw [Finset.card_union_of_disjoint ds,cs,ct],?_⟩
  intro i hi j hj hij
  rcases Finset.mem_union.mp hi with h|h <;> rcases Finset.mem_union.mp hj with u|u
  · exact a i h j u hij
  · exact cross i h j u
  · rw [hg]; exact cross j u i h
  · exact b i h j u hij

end DiagonalRamseyBookDescent

#print axioms DiagonalRamseyBookDescent.regularRows
#print axioms DiagonalRamseyBookDescent.alternatingLoss
#print axioms DiagonalRamseyBookDescent.incompatibleTriples
#print axioms DiagonalRamseyBookDescent.noCommonPage
#print axioms DiagonalRamseyBookDescent.noSimultaneousGain
#print axioms DiagonalRamseyBookDescent.manyBluePivots
