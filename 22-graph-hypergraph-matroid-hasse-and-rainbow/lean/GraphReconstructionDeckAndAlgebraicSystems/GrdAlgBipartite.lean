import GraphReconstructionDeckAndAlgebraicSystems.GrdAlgGraphPoly

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type}

-- Complete bipartite on S,T with all vertices outside the two sides isolated.
def algBipartite (S T : Finset V) (d : Disjoint S T) : SimpleGraph V where
  Adj x y := (x ∈ S ∧ y ∈ T) ∨ (x ∈ T ∧ y ∈ S)
  symm := ⟨fun _ _ h => h.elim (fun e => Or.inr e.symm) (fun e => Or.inl e.symm)⟩
  loopless := ⟨fun _ h => h.elim (fun e => Finset.disjoint_left.mp d e.1 e.2)
    (fun e => Finset.disjoint_left.mp d e.2 e.1)⟩

variable [DecidableEq V]

def algSide (S : Finset V) (i : V) : ℤ := if i ∈ S then 1 else 0

def algLeft (S T : Finset V) : Matrix V (Fin 2) ℤ :=
  Matrix.of fun i j => if j = 0 then algSide S i else algSide T i

def algRight (S T : Finset V) : Matrix (Fin 2) V ℤ :=
  Matrix.of fun j i => if j = 0 then algSide T i else algSide S i

theorem algBipartiteAdj (S T : Finset V) (d : Disjoint S T)
    [DecidableRel (algBipartite S T d).Adj] :
    (algBipartite S T d).adjMatrix ℤ = algLeft S T * algRight S T := by
  ext i j
  rw [SimpleGraph.adjMatrix_apply]
  simp only [Matrix.mul_apply, Fin.sum_univ_two,
    algLeft, algRight, Matrix.of_apply, algSide, algBipartite]
  by_cases hi : i ∈ S
  · have ht := Finset.disjoint_left.mp d hi
    simp [hi, ht]
  · by_cases ht : i ∈ T <;> simp [hi, ht]

variable [Fintype V]

theorem algOrthogonal (S T : Finset V) (d : Disjoint S T) :
    (∑ i : V, algSide S i * algSide T i) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i ∈ S
  · simp [algSide, Finset.disjoint_left.mp d hi]
  · simp [algSide, hi]

theorem algSideSquare (S : Finset V) : (∑ i : V, algSide S i * algSide S i) = S.card := by
  simp [algSide]

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V] [DecidableEq V]

theorem algBipartiteChi (S T : Finset V) (d : Disjoint S T) (hn : 2 ≤ Fintype.card V) :
    algChi (algBipartite S T d) =
    Polynomial.X ^ (Fintype.card V - 2) *
      (Polynomial.X ^ 2 - Polynomial.C ((S.card * T.card : ℕ) : ℤ)) := by
  classical
  rw [algChiAdj, algBipartiteAdj S T d, Matrix.charpoly_mul_comm_of_le _ _ (by simpa using hn),
    Fintype.card_fin]
  congr 1
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0), Matrix.mul_apply,
    algLeft, algRight, Matrix.of_apply]
  simp [algOrthogonal S T d, algSideSquare, sq, mul_comm]

theorem algBipartiteCospectral (S T S' T' : Finset V) (d : Disjoint S T)
    (d' : Disjoint S' T') (hn : 2 ≤ Fintype.card V) (h : S.card*T.card = S'.card*T'.card) :
    algChi (algBipartite S T d) = algChi (algBipartite S' T' d') := by
  rw [algBipartiteChi _ _ _ hn, algBipartiteChi _ _ _ hn, h]

def algSquareIsolate : SimpleGraph (Fin 5) :=
  algBipartite {0,1} {2,3} (by decide)

def algStarFive : SimpleGraph (Fin 5) :=
  algBipartite {0} {1,2,3,4} (by decide)

theorem algCospectralWall : algChi algSquareIsolate = algChi algStarFive ∧
    ¬ Nonempty (algSquareIsolate ≃g algStarFive) := by
  constructor
  · exact algBipartiteCospectral _ _ _ _ _ _ (by decide) (by decide)
  rintro ⟨e⟩
  have hi : ∀ v, ¬ algSquareIsolate.Adj 4 v := by
    unfold algSquareIsolate algBipartite
    decide
  have hf : ∀ v, ∃ w, algStarFive.Adj v w := by
    unfold algStarFive algBipartite
    decide
  obtain ⟨w,hw⟩ := hf (e 4)
  obtain ⟨v,rfl⟩ := e.surjective w
  exact hi v (e.map_adj_iff.mp hw)

end GraphReconstructionDeckAndAlgebraicSystems
