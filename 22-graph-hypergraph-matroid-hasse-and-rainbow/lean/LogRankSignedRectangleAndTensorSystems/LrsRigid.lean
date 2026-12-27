import LogRankSignedRectangleAndTensorSystems.LrsSigned

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

variable {X Y U V : Type} {M : Matrix X Y ℝ} {n : ℕ}
  {a : Fin n → Set X} {b : Fin n → Set Y} {s : Fin n → ℝ}

-- A shortest signed expansion at real rank reproduces every column
-- relation in each of its unsigned right factors.
theorem rigid_right [Fintype X] [Fintype Y] (hn : n ≤ M.rank)
    (e : M = ∑ i, s i • tile (a i) (b i)) (i : Fin n) :
    ∃ v : X → ℝ, bit (b i) = Matrix.vecMul v M := by
  let A : Matrix X (Fin n) ℝ := Matrix.of fun x j => s j * bit (a j) x
  let B : Matrix (Fin n) Y ℝ := Matrix.of fun j y => bit (b j) y
  have eq : M = A * B := by
    rw [e]
    ext x y
    simp only [A, B, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      tile_apply, Matrix.of_apply, mul_assoc]
  rw [eq] at hn
  have full : A.rank = Fintype.card (Fin n) := by
    apply le_antisymm (Matrix.rank_le_card_width A)
    rw [Fintype.card_fin]
    exact hn.trans (Matrix.rank_mul_le_left A B)
  obtain ⟨v,hv⟩ := Matrix.vecMul_surjective_iff_rank_eq_card.mpr full (Pi.single i 1)
  change Matrix.vecMul v A = Pi.single i 1 at hv
  refine ⟨v,?_⟩
  rw [eq, ← Matrix.vecMul_vecMul,hv,Matrix.single_vecMul,one_smul]
  rfl

theorem active_restriction (hs : ∀ i, s i = 1 ∨ s i = -1)
    (e : M = ∑ i, s i • tile (a i) (b i)) (f : U → X) (g : V → Y)
    (p : Fin n → Prop) [DecidablePred p] (active : ∀ i y, g y ∈ b i → p i) :
    srr (M.submatrix f g) ≤ (Finset.univ.filter p).card := by
  rw [← Fintype.card_coe]
  apply srr_le
  apply signedTiles_of_family (fun i => f ⁻¹' a i.val) (fun i => g ⁻¹' b i.val)
    (fun i => s i.val) (fun i => hs i.val)
  ext x y
  rw [Matrix.submatrix_apply, e, Matrix.sum_apply, Matrix.sum_apply]
  let u := fun i => s i * tile (a i) (b i) (f x) (g y)
  change ∑ i, u i = ∑ i : ↥(Finset.univ.filter p), u i.val
  rw [← Finset.sum_subtype (Finset.univ.filter p) (fun _ => Iff.rfl) u]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i hi hnot
  have hz : g y ∉ b i := fun h => hnot (Finset.mem_filter.mpr ⟨hi,active i y h⟩)
  simp [u,tile_apply,bit_of_notMem hz]

theorem rigid_split [Fintype X] [Fintype Y] (h : Binary M) (ht : srr M ≤ M.rank)
    {U' V' : Type} (f : U → X) (g : V → Y) (f' : U' → X) (g' : V' → Y)
    (pairs : ∀ j k, ∃ u v w : Y, ∀ x, M x (g j) + M x u + M x (g' k) + M x v = M x w) :
    srr (M.submatrix f g) + srr (M.submatrix f' g') ≤ srr M := by
  classical
  obtain ⟨a,b,s,hs,e⟩ := srr_spec h
  let p := fun i => ∃ j, g j ∈ b i
  have sep (i) (k) (hk : g' k ∈ b i) : ¬ p i := by
    rintro ⟨j,hj⟩
    obtain ⟨u,v,w,sum⟩ := pairs j k
    obtain ⟨z,hz⟩ := rigid_right ht e i
    have rel : bit (b i) (g j) + bit (b i) u + bit (b i) (g' k) + bit (b i) v = bit (b i) w := by
      rw [hz]
      simp only [Matrix.vecMul, dotProduct, ← Finset.sum_add_distrib, ← mul_add, sum]
    rw [bit_of_mem hj,bit_of_mem hk] at rel
    have two (y) : bit (b i) y = 0 ∨ bit (b i) y = 1 := by
      by_cases hy : y ∈ b i
      · exact .inr (bit_of_mem hy)
      · exact .inl (bit_of_notMem hy)
    rcases two u with hu|hu <;> rcases two v with hv|hv <;>
      rcases two w with hw|hw <;> linarith
  have bound := Nat.add_le_add (active_restriction hs e f g p (fun _ j hj => ⟨j,hj⟩))
    (active_restriction hs e f' g' (fun i => ¬p i) sep)
  rwa [Finset.card_filter_add_card_filter_not,Finset.card_univ,Fintype.card_fin] at bound

end LogRankSignedRectangleAndTensorSystems
