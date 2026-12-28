import GraphReconstructionDeckAndAlgebraicSystems.GrdAlgCardTables

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V]

-- Two successive arcs from the indicated root. Only the starting vertex is fixed.
def algTwoStep (A : V → V → Bool) (x : V) : ℕ :=
  ∑ y : V, if A x y then ∑ z : V, if A y z then 1 else 0 else 0

theorem algTwoStepCongr (A B : V → V → Bool) (p : Equiv.Perm V)
    (e : ∀ x y, A x y = B (p x) (p y)) (x : V) :
    algTwoStep A x = algTwoStep B (p x) := by
  refine Fintype.sum_equiv p _ _ ?_
  intro y
  simp only [e]
  split
  · exact Fintype.sum_equiv p _ _ fun _ => rfl
  · rfl

theorem algTournamentTest (A B : V → V → Bool) (f : V → V → V) (w : V)
    (ht : ((∀ x, A x x = false) ∧ ∀ x y, x ≠ y → A x y ≠ A y x) ∧
      (∀ x, B x x = false) ∧ ∀ x y, x ≠ y → B x y ≠ B y x)
    (hd : (∀ a b, f a a = f b b → a = b) ∧
      (∀ v a b, f v a = f v b → a = b) ∧
      ∀ v x y, x ≠ v → y ≠ v → A x y = B (f v x) (f v y))
    (hw : ∀ u, algTwoStep A w ≠ algTwoStep B u) :
    AlgTour A ∧ AlgTour B ∧ AlgDirectedDeck A B ∧ ¬ AlgDirectedIso A B := by
  refine ⟨ht.1, ht.2, algDeckFromRows _ f hd, ?_⟩
  rintro ⟨p,hp⟩
  exact hw (p w) (algTwoStepCongr A B p hp w)

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

def algTourFourA := algArc ![2,4,1,7]

def algTourFourB := algArc ![0,5,9,3]

def algRowsFour : Fin 4 → Fin 4 → Fin 4 :=
  ![![1,3,0,2], ![0,2,1,3], ![2,0,3,1], ![1,2,3,0]]

theorem algTournamentFour :
    AlgTour algTourFourA ∧ AlgTour algTourFourB ∧
    AlgDirectedDeck algTourFourA algTourFourB ∧ ¬ AlgDirectedIso algTourFourA algTourFourB := by
  apply algTournamentTest _ _ algRowsFour 0
  · decide
  · decide
  · decide

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

def algTourFiveA := algArc ![16,5,9,3,14]

def algTourFiveB := algArc ![8,5,17,6,11]

def algRowsFive : Fin 5 → Fin 5 → Fin 5 :=
  ![![2,0,3,1,4],
    ![0,4,1,2,3],
    ![2,1,0,3,4],
    ![3,4,0,1,2],
    ![0,1,2,4,3]]

theorem algTournamentFive :
    AlgTour algTourFiveA ∧ AlgTour algTourFiveB ∧
    AlgDirectedDeck algTourFiveA algTourFiveB ∧ ¬ AlgDirectedIso algTourFiveA algTourFiveB := by
  apply algTournamentTest _ _ algRowsFive 4
  · decide
  · decide
  · decide

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

def algTourSixA := algArc ![16,5,9,19,38,15]

def algTourSixB := algArc ![4,17,34,7,13,27]

def algRowsSix : Fin 6 → Fin 6 → Fin 6 :=
  ![![4,1,0,2,5,3],
    ![0,3,1,4,2,5],
    ![2,0,5,3,1,4],
    ![2,3,0,1,5,4],
    ![0,1,4,3,2,5],
    ![1,3,2,5,4,0]]

theorem algTournamentSix :
    AlgTour algTourSixA ∧ AlgTour algTourSixB ∧
    AlgDirectedDeck algTourSixA algTourSixB ∧ ¬ AlgDirectedIso algTourSixA algTourSixB := by
  apply algTournamentTest _ _ algRowsSix 0
  · decide
  · decide
  · decide

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

def algTourEightA := algArc ![42,76,137,224,15,86,149,51]

def algTourEightB := algArc ![14,148,168,194,45,75,23,113]

def algRowsEight : Fin 8 → Fin 8 → Fin 8 :=
  ![![4,0,1,2,6,5,3,7],
    ![2,5,0,3,4,7,6,1],
    ![0,3,6,1,5,2,7,4],
    ![1,2,3,7,0,4,5,6],
    ![1,2,3,7,0,4,5,6],
    ![0,1,4,2,6,3,7,5],
    ![5,0,2,3,4,6,1,7],
    ![3,6,0,1,5,7,4,2]]

theorem algTournamentEight :
    AlgTour algTourEightA ∧ AlgTour algTourEightB ∧
    AlgDirectedDeck algTourEightA algTourEightB ∧ ¬ AlgDirectedIso algTourEightA algTourEightB := by
  apply algTournamentTest _ _ algRowsEight 0
  · decide
  · decide
  · decide

end GraphReconstructionDeckAndAlgebraicSystems
