import GraphReconstructionDeckAndAlgebraicSystems.GrdTreeImprove
import GraphReconstructionDeckAndAlgebraicSystems.GrdTreeRadius

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} {G H : SimpleGraph V} {p : Equiv.Perm V} {c a : V}

variable [Fintype V]

noncomputable def treeLevel (G : SimpleGraph V) (k : ℕ) : Finset V :=
  Finset.univ.filter fun x => k ≤ valence G x

theorem treeLevel_mem (x : V) (k : ℕ) : x ∈ treeLevel G k ↔ k ≤ valence G x := by
  simp [treeLevel]

theorem treeValence_positive (hn : 2 ≤ Fintype.card V) (hc : G.Connected) (x : V) :
    1 ≤ valence G x := by
  classical
  rw [valence_degree]
  apply (G.degree_pos_iff_exists_adj x).mpr
  obtain ⟨y,hy⟩ := Fintype.exists_ne_of_one_lt_card hn x
  obtain ⟨w,_⟩ := hc.exists_isPath x y
  cases w with
  | nil => exact (hy rfl).elim
  | cons e _ => exact ⟨_,e⟩

theorem treeLevel_bound (hn : 2 ≤ Fintype.card V) (ht : G.IsTree) :
    (treeLevel G 2).card + (treeLevel G 3).card + 2 ≤ Fintype.card V := by
  classical
  have hs : (∑ v, (1 + (if 2 ≤ valence G v then 1 else 0) +
      (if 3 ≤ valence G v then 1 else 0))) ≤ dartMass G := by
    apply Finset.sum_le_sum
    intro v _
    have := treeValence_positive hn ht.connected v
    split <;> split <;> omega
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one, Finset.sum_boole, Finset.sum_boole, Nat.cast_id, Nat.cast_id,
    dartMass_eq] at hs
  have he := ht.card_edgeFinset
  unfold treeLevel
  omega

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} {G H : SimpleGraph V} {p : Equiv.Perm V} {c a : V}

variable [Fintype V]

theorem treePath_middle {x y : V} {w : G.Walk x y} (hw : w.IsPath)
    (i : ℕ) (hi : i + 1 < w.length) : w.getVert (i + 1) ∈ treeLevel G 2 := by
  classical
  have hne : w.getVert i ≠ w.getVert (i + 2) := by
    intro e
    have := hw.getVert_injOn (show i ≤ w.length by omega) (show i + 2 ≤ w.length by omega) e
    omega
  have hsub : ({w.getVert i,w.getVert (i+2)} : Finset V) ⊆ G.neighborFinset (w.getVert (i+1)) := by
    rw [Finset.insert_subset_iff, Finset.singleton_subset_iff, SimpleGraph.mem_neighborFinset,
      SimpleGraph.mem_neighborFinset]
    exact ⟨(w.adj_getVert_succ (i := i) (by omega)).symm,w.adj_getVert_succ hi⟩
  rw [treeLevel_mem, valence_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    ← Finset.card_pair hne]
  exact Finset.card_le_card hsub

theorem treePath_length {x y : V} {w : G.Walk x y} (hw : w.IsPath) :
    w.length ≤ (treeLevel G 2).card + 1 := by
  let f (i : ℕ) := w.getVert (i + 1)
  have hs : (Finset.range (w.length - 1)).card ≤ (treeLevel G 2).card := by
    apply Finset.card_le_card_of_injOn f
    · intro i hi
      have := Finset.mem_range.mp hi
      exact treePath_middle hw i (by omega)
    · intro i hi j hj hij
      have a := Finset.mem_range.mp hi
      have b := Finset.mem_range.mp hj
      have := hw.getVert_injOn (show i + 1 ≤ w.length by omega)
        (show j + 1 ≤ w.length by omega) hij
      omega
  rw [Finset.card_range] at hs
  omega

theorem treeFork_distance (hn : 2 ≤ Fintype.card V) (ht : G.IsTree) (x y : V) :
    G.dist x y + (treeLevel G 3).card + 1 ≤ Fintype.card V := by
  obtain ⟨w,hw,he⟩ := (ht.connected x y).exists_path_of_dist
  have h₁ := treeLevel_bound hn ht
  have h₂ := treePath_length hw
  omega

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} {G H : SimpleGraph V} {p : Equiv.Perm V} {c a : V}

variable [Fintype V]

theorem treeAtMostOneFork (hn : 3 ≤ Fintype.card V) (ht : G.IsTree)
    (hf : (treeLevel G 3).card ≤ 1) : VertexReconstructible G := by
  apply treeSingleFork hn ht
  intro x y hx hy
  exact Finset.card_le_one.mp hf x ((treeLevel_mem x 3).mpr hx)
    y ((treeLevel_mem y 3).mpr hy)

theorem treeLongDiameter (hn : 3 ≤ Fintype.card V) (ht : G.IsTree)
    (hd : ∃ x y, Fintype.card V ≤ G.dist x y + 2) : VertexReconstructible G := by
  obtain ⟨x,y,hxy⟩ := hd
  have h := treeFork_distance (by omega) ht x y
  exact treeAtMostOneFork hn ht (by omega)

theorem treeThroughSeven (hn : 3 ≤ Fintype.card V) (hu : Fintype.card V ≤ 7)
    (ht : G.IsTree) : VertexReconstructible G := by
  by_cases hd : ∀ x y, G.dist x y ≤ 4
  · exact treeDiameterFour hn ht hd
  push Not at hd
  obtain ⟨x,y,hxy⟩ := hd
  exact treeLongDiameter hn ht ⟨x,y,by omega⟩

end GraphReconstructionDeckAndAlgebraicSystems
