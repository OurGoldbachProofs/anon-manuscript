import LogRankSignedRectangleAndTensorSystems.LrsLeaves
import LogRankSignedRectangleAndTensorSystems.LrsCover
import LogRankSignedRectangleAndTensorSystems.LrsRowCode

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

variable {X Y : Type} {M : Matrix X Y ℝ}

noncomputable def flipTable (M : Matrix X Y ℝ) : Matrix X Y ℝ :=
  Matrix.of fun x y => 1 - M x y

theorem flip_binary (h : Binary M) : Binary (flipTable M) := by
  intro x y
  rcases h x y with e|e <;> simp [flipTable,e]

-- The two disjoint families of leaves have independent minima.
noncomputable def chi (M : Matrix X Y ℝ) : ℕ := nrr M + nrr (flipTable M)

theorem protocol_partition [Fintype X] [Fintype Y] {p : ProtocolTree X Y}
    (h : Computes M Finset.univ Finset.univ p) :
    HasSumTiles M (leafCount true p) ∧ HasSumTiles (flipTable M) (leafCount false p) := by
  have h1 : M = transcript p true Set.univ Set.univ := by
    ext x y
    rw [← h x (Finset.mem_univ _) y (Finset.mem_univ _)]
    cases he : output p x y <;> simp [digit, transcript, he, tile_apply, bit]
  have h0 : flipTable M = transcript p false Set.univ Set.univ := by
    ext x y
    change 1 - M x y = _
    rw [← h x (Finset.mem_univ _) y (Finset.mem_univ _)]
    cases he : output p x y <;> simp [digit, transcript, he, tile_apply, bit]
  constructor
  · rw [h1]
    exact transcript_sum _ _ _ _
  · rw [h0]
    exact transcript_sum _ _ _ _

theorem chi_le_power [Fintype X] [Fintype Y] (h : Binary M) : chi M ≤ 2 ^ D M := by
  obtain ⟨p,hp,e⟩ := D_spec h
  obtain ⟨u,v⟩ := protocol_partition e
  exact (Nat.add_le_add (nrr_le u) (nrr_le v)).trans
    ((leaf_capacity p).trans (Nat.pow_le_pow_right (by decide) hp))

theorem partition_lower [Fintype X] [Fintype Y] (h : Binary M) : Nat.clog 2 (chi M) ≤ D M :=
  Nat.clog_le_of_le_pow (chi_le_power h)

theorem nrr_le_chi (M : Matrix X Y ℝ) : nrr M ≤ chi M := Nat.le_add_right _ _

theorem mehlhorn_schmidt [Fintype X] [Fintype Y] (h : Binary M) :
    Nat.clog 2 M.rank ≤ D M :=
  (Nat.clog_mono_right 2 ((rank_le_srr h).trans
    ((srr_le_nrr h).trans (nrr_le_chi M)))).trans (partition_lower h)

theorem cover_lower [Fintype X] [Fintype Y] (h : Binary M) :
    Nat.clog 2 (coverNumber M) ≤ D M :=
  (Nat.clog_mono_right 2 ((cover_le_partition h).trans (nrr_le_chi M))).trans (partition_lower h)

theorem fooling_lower [Fintype X] [Fintype Y] {I : Type} [Fintype I]
    {x : I → X} {y : I → Y} (h : Binary M) (hf : Fooling M x y) :
    Nat.clog 2 (Fintype.card I) ≤ D M :=
  (Nat.clog_mono_right 2 (fooling_bound hf (cover_spec h))).trans (cover_lower h)

end LogRankSignedRectangleAndTensorSystems
