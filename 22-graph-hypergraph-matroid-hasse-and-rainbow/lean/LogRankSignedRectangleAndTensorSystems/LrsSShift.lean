import LogRankSignedRectangleAndTensorSystems.LrsSCross

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

variable {X Y : Type} {M : Matrix X Y ℝ} {n : ℕ}

theorem signed_pair (a : Set X) (b : Set Y) {s : ℝ} (h : s = 1 ∨ s = -1) :
    ∃ p r : Set X, ∃ q t : Set Y,
      ∀ x y, 1 + s * tile a b x y = tile p q x y + tile r t x y := by
  classical
  rcases h with rfl|rfl
  · refine ⟨Set.univ,a,Set.univ,b, fun x y => ?_⟩
    rw [one_mul, tile_apply Set.univ Set.univ, bit_of_mem (Set.mem_univ _),
      bit_of_mem (Set.mem_univ _), one_mul]
  · refine ⟨aᶜ,a,Set.univ,bᶜ, fun x y => ?_⟩
    by_cases hx : x ∈ a <;> by_cases hy : y ∈ b <;>
      simp [tile_apply, bit, Set.indicator, hx, hy]

theorem signed_shift (h : HasSignedTiles M n) :
    HasSumTiles (affineTable n 1 M) (2 * n) := by
  obtain ⟨a,b,s,hs,e⟩ := h
  choose p r q t ht using fun i => signed_pair (a i) (b i) (hs i)
  have k : Fintype.card (Fin n ⊕ Fin n) = 2 * n := by simp [two_mul]
  rw [← k]
  apply sumTiles_of_family (Sum.elim p r) (Sum.elim q t)
  rw [Fintype.sum_sum_type, e]
  ext x y
  simp only [affineTable, Matrix.of_apply, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, one_mul, Sum.elim_inl, Sum.elim_inr]
  have H := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => ht i x y)
  simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] using H

theorem signed_cross_encode (h : HasSignedTiles M n) :
    ∃ A : X → Finset (Fin (2*n)), ∃ B : Y → Finset (Fin (2*n)),
      ∀ x y, ((A x ∩ B y).card : ℝ) = n + M x y := by
  obtain ⟨A,B,e⟩ := sumTiles_iff_cross.mp (signed_shift h)
  refine ⟨A,B,fun x y => ?_⟩
  change crossTable A B x y = _
  rw [← e]
  simp [affineTable]

theorem hls_adjacent_levels (hb : Binary M) (h : HasSignedTiles M n) :
    ∃ A : X → Finset (Fin (2*n)), ∃ B : Y → Finset (Fin (2*n)),
      (∀ x y, (A x ∩ B y).card = n ∨ (A x ∩ B y).card = n + 1) ∧
      M = affineTable (-(n : ℝ)) 1 (crossTable A B) := by
  obtain ⟨A,B,e⟩ := signed_cross_encode h
  refine ⟨A,B,?_,?_⟩
  · intro x y
    have eq := e x y
    rcases hb x y with h0|h1
    · left
      rw [h0, add_zero] at eq
      exact_mod_cast eq
    · right
      rw [h1] at eq
      exact_mod_cast eq
  · ext x y
    simp only [crossTable, affineTable, Matrix.of_apply, one_mul, e]
    ring

end LogRankSignedRectangleAndTensorSystems
