import LogRankSignedRectangleAndTensorSystems.LrsSix
import LogRankSignedRectangleAndTensorSystems.LrsSCycle
import LogRankSignedRectangleAndTensorSystems.LrsRigid
import LogRankSignedRectangleAndTensorSystems.LrsSFactor

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

theorem diagonal_rank {X Y U V : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
    (M : Matrix X Y ℝ) (N : Matrix U V ℝ) :
    (Matrix.fromBlocks M 0 0 N).rank = M.rank + N.rank := by
  obtain ⟨⟨A,B,h⟩,P,Q,h'⟩ := rank_factor M
  obtain ⟨⟨C,D,g⟩,R,S,g'⟩ := rank_factor N
  apply le_antisymm
  · have e : Matrix.fromBlocks M 0 0 N =
        Matrix.fromBlocks A 0 0 C * Matrix.fromBlocks B 0 0 D := by
      simp only [Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
        ← h, ← g]
    rw [e]
    apply (Matrix.rank_mul_le_left _ _).trans
    simpa using Matrix.rank_le_card_width (Matrix.fromBlocks A 0 0 C)
  · have e : Matrix.fromBlocks P 0 0 R * Matrix.fromBlocks M 0 0 N *
        Matrix.fromBlocks Q 0 0 S = 1 := by
      simp only [Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero,
        zero_add, h', g', Matrix.fromBlocks_one]
    have lo := (Matrix.rank_mul_le_left (Matrix.fromBlocks P 0 0 R * Matrix.fromBlocks M 0 0 N)
        (Matrix.fromBlocks Q 0 0 S)).trans (Matrix.rank_mul_le_right _ _)
    rwa [e,Matrix.rank_one,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at lo

abbrev JointIndex := Fin 4 ⊕ Fin 6

noncomputable def diagonalTable : Matrix JointIndex JointIndex ℝ :=
  Matrix.fromBlocks squareCycle 0 0 six

noncomputable def joined : Matrix JointIndex (Option JointIndex) ℝ :=
  Matrix.of fun x y => y.elim 1 (diagonalTable x)

theorem joined_binary : Binary joined := by
  rintro (x|x) (_|(_|_))
  · exact .inr rfl
  · exact cycle_binary _ _
  · exact .inl rfl
  · exact .inr rfl
  · exact .inl rfl
  · exact six_binary _ _

theorem joined_pairs (j : Fin 4) (k : Fin 6) (x : JointIndex) :
    joined x (some (.inl j)) + joined x (some (.inl (j+2))) +
      joined x (some (.inr k)) + joined x (some (.inr (5-k))) = joined x none := by
  have h : ∀ i j : Fin 4, cycleBit i (j+2) = !(cycleBit i j) := by decide
  have g : ∀ i j : Fin 6,
      (sixMask i).testBit (5-j).val = !(sixMask i).testBit j.val := by decide
  rcases x with i|i
  · change squareCycle i j + squareCycle i (j+2) + 0 + 0 = 1
    simp only [squareCycle, Matrix.of_apply,h]
    cases cycleBit i j <;> simp
  · change 0 + 0 + six i k + six i (5-k) = 1
    simp only [six, Matrix.of_apply,g]
    cases (sixMask i).testBit k.val <;> simp

theorem joined_rank : joined.rank = 7 := by
  have hd : diagonalTable.rank = 7 := by
    rw [diagonalTable,diagonal_rank,cycle_rank,
      le_antisymm (rank_le_signedTiles six_signed) six_rank_lower]
  apply le_antisymm
  · rw [← hd, Matrix.rank_eq_finrank_span_cols,Matrix.rank_eq_finrank_span_cols]
    apply Submodule.finrank_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨_|j,rfl⟩
    · have eq : joined.col none = diagonalTable.col (.inl 0) + diagonalTable.col (.inl 2) +
          diagonalTable.col (.inr 0) + diagonalTable.col (.inr 5) :=
        funext fun x => (joined_pairs 0 0 x).symm
      have h (j) : diagonalTable.col j ∈ Submodule.span ℝ (Set.range diagonalTable.col) :=
        Submodule.subset_span (Set.mem_range_self j)
      rw [eq]
      exact add_mem (add_mem (add_mem (h _) (h _)) (h _)) (h _)
    · exact Submodule.subset_span (Set.mem_range_self (f := diagonalTable.col) j)
  · rw [← hd]
    exact Matrix.rank_submatrix_le joined id some

theorem joined_signed_lower : 8 ≤ srr joined := by
  by_contra! bad
  have ht : srr joined ≤ joined.rank := by rw [joined_rank]; omega
  have hl : srr squareCycle + srr six ≤ srr joined := by
    apply rigid_split joined_binary ht (Sum.inl : Fin 4 → JointIndex)
      (fun y : Fin 4 => some (.inl y)) Sum.inr (fun z : Fin 6 => some (.inr z))
    exact fun j k => ⟨some (.inl (j+2)),some (.inr (5-k)),none,joined_pairs j k⟩
  have := six_rank_lower.trans (rank_le_srr six_binary)
  rw [cycle_signed_partition.1] at hl
  omega

theorem joined_nrr : nrr joined = 10 := by
  have hf : Fooling joined id some := by
    constructor
    · rintro (i|i)
      · exact cycle_fooling.1 i
      · exact six_fooling.1 i
    · rintro (i|i) (j|j) ne
      · exact cycle_fooling.2 i j (fun e => ne (congrArg Sum.inl e))
      · exact .inl rfl
      · exact .inl rfl
      · exact six_fooling.2 i j (fun e => ne (congrArg Sum.inr e))
  have eq : Fintype.card JointIndex = 10 := by simp [JointIndex]
  rw [← eq]
  exact le_antisymm (nrr_le (sumTiles_rows joined_binary)) (fooling_nrr joined_binary hf)

theorem joined_signed_upper : srr joined ≤ 8 := by
  let a : Fin 4 ⊕ Fin 4 → Set JointIndex := Sum.elim
    (fun i => {x | Sum.elim (fun j => j = i) (fun _ => False) x})
    (fun i => {x | Sum.elim (fun _ => False) (fun j => j ∈ sixRow i) x})
  let b : Fin 4 ⊕ Fin 4 → Set (Option JointIndex) := Sum.elim
    (fun i => {y | y.elim True (Sum.elim (fun j => cycleBit i j = true) (fun _ => False))})
    (fun i => {y | y.elim True (Sum.elim (fun _ => False) (fun j => j ∈ sixCol i))})
  let s : Fin 4 ⊕ Fin 4 → ℝ := Sum.elim (fun _ => 1) (fun i => if i = 0 then -1 else 1)
  rw [← show Fintype.card (Fin 4 ⊕ Fin 4) = 8 by simp]
  apply srr_le
  apply signedTiles_of_family a b s
  · rintro (i|i)
    · exact .inl rfl
    · by_cases hi : i = 0 <;> simp [s,hi]
  · ext x y
    rw [Matrix.sum_apply,Fintype.sum_sum_type]
    rcases x with x|x
    · have hz (i : Fin 4) : bit (a (.inr i)) (.inl x) = 0 :=
        bit_of_notMem (by simp [a])
      simp only [tile_apply,Matrix.smul_apply,smul_eq_mul,hz,zero_mul,mul_zero,
        Finset.sum_const_zero,add_zero]
      rw [Finset.sum_eq_single x]
      · have hx : Sum.inl x ∈ a (.inl x) := by simp [a]
        rw [bit_of_mem hx,one_mul,show s (.inl x) = 1 from rfl,one_mul]
        rcases y with _ | (j|j)
        · exact (bit_of_mem (show none ∈ b (.inl x) by simp [b])).symm
        · change squareCycle x j = _
          by_cases he : cycleBit x j = true <;> simp [squareCycle,b,bit,Set.indicator,he]
        · exact (bit_of_notMem (show some (Sum.inr j) ∉ b (.inl x) by simp [b])).symm
      · intro i _ ne
        rw [bit_of_notMem (show Sum.inl x ∉ a (.inl i) by simp [a,Ne.symm ne]),
          zero_mul,mul_zero]
      · simp
    · have hz (i : Fin 4) : bit (a (.inl i)) (.inr x) = 0 :=
        bit_of_notMem (by simp [a])
      simp only [tile_apply,Matrix.smul_apply,smul_eq_mul,hz,zero_mul,mul_zero,
        Finset.sum_const_zero,zero_add]
      rcases y with _ | (j|j)
      · have hs : ∀ u : Fin 6, (1 : ℤ) = ∑ i : Fin 4, (if i = 0 then (-1 : ℤ) else 1) *
            (if Nat.testBit (![7,11,21,38] i) u.val then (1 : ℤ) else 0) := by decide +kernel
        have he := congrArg (fun q : ℤ => (q : ℝ)) (hs x)
        simp only [Int.cast_sum, Int.cast_mul, apply_ite (fun z : ℤ => (z : ℝ)),
          Int.cast_one, Int.cast_zero, Int.cast_neg] at he
        change (1 : ℝ) = _
        simp only [s,a,b,bit,Set.indicator,sixRow,Sum.elim_inr,Set.mem_ofPred_eq,Option.elim_none]
        refine he.trans ?_
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : Nat.testBit (![7,11,21,38] i) x.val = true <;> simp [h]
      · have hb (i : Fin 4) : bit (b (.inr i)) (some (.inl j)) = 0 :=
          bit_of_notMem (by simp [b])
        simp only [hb,mul_zero,Finset.sum_const_zero]
        rfl
      · have hs : ∀ u v : Fin 6, (if (sixMask u).testBit v.val then (1 : ℤ) else 0) =
            ∑ i : Fin 4, (if i = 0 then (-1 : ℤ) else 1) *
              ((if Nat.testBit (![7,11,21,38] i) u.val then (1 : ℤ) else 0) *
               (if Nat.testBit (![56,25,52,42] i) v.val then (1 : ℤ) else 0)) := by
          decide +kernel
        have he := congrArg (fun q : ℤ => (q : ℝ)) (hs x j)
        simp only [Int.cast_sum, Int.cast_mul, apply_ite (fun z : ℤ => (z : ℝ)),
          Int.cast_one, Int.cast_zero, Int.cast_neg] at he
        change six x j = _
        simp only [six,s,a,b,bit,Set.indicator,sixRow,sixCol,Sum.elim_inr,Set.mem_ofPred_eq,Option.elim_some,Matrix.of_apply]
        refine he.trans ?_
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : Nat.testBit (![7,11,21,38] i) x.val = true <;>
          by_cases g : Nat.testBit (![56,25,52,42] i) j.val = true <;> simp [h,g]

theorem strict_triple : joined.rank = 7 ∧ srr joined = 8 ∧ nrr joined = 10 :=
  ⟨joined_rank,le_antisymm joined_signed_upper joined_signed_lower,joined_nrr⟩

end LogRankSignedRectangleAndTensorSystems
