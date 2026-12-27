import LogRankSignedRectangleAndTensorSystems.LrsSigned

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

variable {X Y : Type} [Fintype X] [Fintype Y]

noncomputable def entryPair (W M : Matrix X Y ℝ) : ℝ :=
  ∑ x, ∑ y, W x y * M x y

noncomputable def rectangleNorm (W : Matrix X Y ℝ) : ℝ := by
  classical
  exact Finset.univ.sup' Finset.univ_nonempty fun p : Set X × Set Y => |entryPair W (tile p.1 p.2)|

theorem rectangleNorm_ge (W : Matrix X Y ℝ) (a : Set X) (b : Set Y) :
    |entryPair W (tile a b)| ≤ rectangleNorm W := by
  classical
  exact Finset.le_sup' (fun p : Set X × Set Y => |entryPair W (tile p.1 p.2)|)
    (Finset.mem_univ (a, b))

theorem rectangleNorm_attained (W : Matrix X Y ℝ) :
    ∃ a : Set X, ∃ b : Set Y, rectangleNorm W = |entryPair W (tile a b)| := by
  classical
  obtain ⟨⟨a, b⟩, _, he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun p : Set X × Set Y => |entryPair W (tile p.1 p.2)|)
  exact ⟨a, b, he⟩

theorem signedDual {M : Matrix X Y ℝ} {n : ℕ} (h : HasSignedTiles M n)
    (W : Matrix X Y ℝ) : |entryPair W M| ≤ n * rectangleNorm W := by
  obtain ⟨a, b, s, hs, he⟩ := h
  have eq : entryPair W M = ∑ i, s i * entryPair W (tile (a i) (b i)) := by
    rw [he]
    simp only [entryPair, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ (α := Fin n)) (t := Finset.univ (α := X))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => ?_
    exact mul_left_comm _ _ _
  rw [eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hu : ∀ i, |s i * entryPair W (tile (a i) (b i))| ≤ rectangleNorm W := by
    intro i
    rw [abs_mul, show |s i| = 1 from by rcases hs i with e|e <;> simp [e], one_mul]
    exact rectangleNorm_ge _ _ _
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => hu i)

theorem frobeniusLower {M : Matrix X Y ℝ} (h : Binary M) :
    ∑ x, ∑ y, M x y ^ 2 ≤ srr M * rectangleNorm M := by
  have hdual := (le_abs_self _).trans (signedDual (srr_spec h) M)
  simpa only [entryPair, sq] using hdual

end LogRankSignedRectangleAndTensorSystems
