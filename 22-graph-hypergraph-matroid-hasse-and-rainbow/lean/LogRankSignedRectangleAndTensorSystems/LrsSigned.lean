import LogRankSignedRectangleAndTensorSystems.LrsBase

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

variable {X Y I : Type} {M : Matrix X Y ℝ} {n : ℕ}

-- Positive terms partition the 1-support of a binary matrix. Signed tiles
-- may overlap anywhere, including cells at which the output vanishes.
def HasSumTiles (M : Matrix X Y ℝ) (n : ℕ) : Prop :=
  ∃ a : Fin n → Set X, ∃ b : Fin n → Set Y, M = ∑ i, tile (a i) (b i)

def HasSignedTiles (M : Matrix X Y ℝ) (n : ℕ) : Prop :=
  ∃ a : Fin n → Set X, ∃ b : Fin n → Set Y, ∃ s : Fin n → ℝ,
    (∀ i, s i = 1 ∨ s i = -1) ∧ M = ∑ i, s i • tile (a i) (b i)

-- Use the numerical minima on representable matrices only.
noncomputable def nrr (M : Matrix X Y ℝ) : ℕ := sInf {n | HasSumTiles M n}

noncomputable def srr (M : Matrix X Y ℝ) : ℕ := sInf {n | HasSignedTiles M n}

theorem nrr_le (h : HasSumTiles M n) : nrr M ≤ n :=
  Nat.sInf_le (s := {k | HasSumTiles M k}) h

theorem srr_le (h : HasSignedTiles M n) : srr M ≤ n :=
  Nat.sInf_le (s := {k | HasSignedTiles M k}) h

theorem sumTiles_of_family [Fintype I] (a : I → Set X) (b : I → Set Y)
    (h : M = ∑ i, tile (a i) (b i)) : HasSumTiles M (Fintype.card I) := by
  let e := (Fintype.equivFin I).symm
  exact ⟨a ∘ e, b ∘ e, h.trans (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm⟩

theorem signedTiles_of_family [Fintype I] (a : I → Set X) (b : I → Set Y)
    (s : I → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (h : M = ∑ i, s i • tile (a i) (b i)) : HasSignedTiles M (Fintype.card I) := by
  let e := (Fintype.equivFin I).symm
  exact ⟨a ∘ e, b ∘ e, s ∘ e, fun i => hs (e i),
    h.trans (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm⟩

theorem signed_of_sumTiles (h : HasSumTiles M n) : HasSignedTiles M n := by
  obtain ⟨a,b,e⟩ := h
  exact ⟨a,b,fun _ => 1,fun _ => Or.inl rfl,by simpa only [one_smul] using e⟩

theorem bit_of_binary (h : Binary M) (x : X) (y : Y) :
    bit {z | M z y = 1} x = M x y := by
  rcases h x y with h0|h1
  · rw [bit_of_notMem, h0]
    change M x y ≠ 1
    exact h0 ▸ zero_ne_one
  · exact (bit_of_mem (show x ∈ {z | M z y = 1} from h1)).trans h1.symm

theorem sumTiles_rows [Fintype X] (h : Binary M) : HasSumTiles M (Fintype.card X) := by
  classical
  apply sumTiles_of_family (fun i => {i}) (fun i => {y | M i y = 1})
  ext x y
  rw [Matrix.sum_apply, Finset.sum_eq_single x]
  · rw [tile_apply, bit_of_mem (Set.mem_singleton x), one_mul]
    exact (bit_of_binary (M := M.transpose) (fun i j => h j i) y x).symm
  · intro i _ hi
    rw [tile_apply, bit_of_notMem (show x ∉ ({i} : Set X) from Ne.symm hi), zero_mul]
  · simp

theorem nrr_spec [Fintype X] (h : Binary M) : HasSumTiles M (nrr M) :=
  Nat.sInf_mem (s := {k | HasSumTiles M k}) ⟨_, sumTiles_rows h⟩

theorem srr_spec [Fintype X] (h : Binary M) : HasSignedTiles M (srr M) :=
  Nat.sInf_mem (s := {k | HasSignedTiles M k}) ⟨_, signed_of_sumTiles (sumTiles_rows h)⟩

theorem srr_le_nrr [Fintype X] (h : Binary M) : srr M ≤ nrr M :=
  srr_le (signed_of_sumTiles (nrr_spec h))

theorem rank_le_signedTiles [Fintype Y] (h : HasSignedTiles M n) : M.rank ≤ n := by
  obtain ⟨a,b,s,_,he⟩ := h
  let A : Matrix X (Fin n) ℝ := Matrix.of fun x i => s i * bit (a i) x
  let B : Matrix (Fin n) Y ℝ := Matrix.of fun i y => bit (b i) y
  have e : M = A * B := by
    rw [he]
    ext x y
    simp only [A, B, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      tile_apply, Matrix.of_apply, mul_assoc]
  rw [e]
  exact (Matrix.rank_mul_le_left A B).trans ((Matrix.rank_le_card_width A).trans_eq (Fintype.card_fin n))

theorem rank_le_srr [Fintype X] [Fintype Y] (h : Binary M) : M.rank ≤ srr M :=
  rank_le_signedTiles (srr_spec h)

end LogRankSignedRectangleAndTensorSystems
