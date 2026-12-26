import GraphMatroidZenithCore.CliquePath

/-! Exact determinant and matching support of the disjoint tests. -/

namespace GraphMatroidZenith
open Matrix Finset

abbrev TestSwitch (U E : Type) := U ⊕ (Fin 2 × E)

variable {U E K : Type}

def switchStage : TestSwitch U E → U ⊕ E
  | .inl i => .inl i
  | .inr e => .inr e.2

def switchSide : TestSwitch U E → Fin 2
  | .inl _ => 0
  | .inr e => e.1

theorem switchStage_side {x y : TestSwitch U E} (hs : switchSide x = switchSide y)
    (ht : switchStage x = switchStage y) : x = y := by
  rcases x with i|⟨a,e⟩ <;> rcases y with j|⟨b,f⟩ <;>
    simp_all [switchStage,switchSide]

def MatchingMatrix [Zero K] [One K] {I : Type} (A : Matrix I I K) : Prop :=
  ∀ i j, A i j ≠ 0 → i ≠ j ∧ A i j = 1 ∧ A j i = 1 ∧ ∀ x, A i x ≠ 0 → x = j

variable [DecidableEq E] [CommRing K]

def testMatrix (U E K : Type) [DecidableEq E] [CommRing K] :
    Matrix (TestSwitch U E) (TestSwitch U E) K :=
  fromBlocks 0 0 0 (blockDiagonal fun _ : E =>
    (of fun i j : Fin 2 => if i = j then (0 : K) else 1))

theorem testMatrix_support {x y : TestSwitch U E} (h : testMatrix U E K x y ≠ 0) :
    switchStage x = switchStage y ∧ switchSide x ≠ switchSide y ∧
    testMatrix U E K x y = 1 ∧ testMatrix U E K y x = 1 := by
  rcases x with i|⟨a,e⟩ <;> rcases y with j|⟨b,f⟩ <;>
    simp [testMatrix,blockDiagonal_apply] at h
  obtain ⟨he,hb,_⟩ := h
  simp [switchStage,switchSide,testMatrix,blockDiagonal_apply,he,hb,Ne.symm hb]

theorem testMatrix_matching : MatchingMatrix (testMatrix U E K) := by
  intro i j h
  obtain ⟨ht,hs,h₁,h₂⟩ := testMatrix_support h
  refine ⟨fun e => hs (congrArg switchSide e),h₁,h₂,?_⟩
  intro x hx
  obtain ⟨ht',hs',_⟩ := testMatrix_support hx
  exact switchStage_side (by omega) (ht'.symm.trans ht)

variable [DecidableEq U]

def testBlock (x : TestSwitch U E → K) (e : E) : Matrix (Fin 2) (Fin 2) K :=
  of fun i j => if i = j then x (.inr (i,e)) else 1

theorem testMatrix_split (x : TestSwitch U E → K) :
    testMatrix U E K + diagonal x =
      fromBlocks (diagonal fun i => x (.inl i)) 0 0 (blockDiagonal (testBlock x)) := by
  ext i j
  rcases i with i|⟨a,e⟩ <;> rcases j with j|⟨b,f⟩ <;>
    simp [testMatrix,diagonal_apply,testBlock,blockDiagonal_apply]
  by_cases h : e = f <;> by_cases h' : a = b <;> simp [h,h']

variable [Fintype U] [Fintype E]

theorem testMatrix_det (x : TestSwitch U E → K) :
    (testMatrix U E K + diagonal x).det =
    (∏ i, x (.inl i)) * ∏ e, (x (.inr (0,e)) * x (.inr (1,e)) - 1) := by
  rw [testMatrix_split,det_fromBlocks_zero₂₁,det_diagonal,det_blockDiagonal]
  simp [testBlock,det_fin_two]

end GraphMatroidZenith
