import LogRankSignedRectangleAndTensorSystems.LrsSFactor

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

variable {X Y U V : Type}

theorem kron_binary {M : Matrix X Y ℝ} {N : Matrix U V ℝ} (h : Binary M) (g : Binary N) :
    Binary (Matrix.kronecker M N) := by
  rintro ⟨x,u⟩ ⟨y,v⟩
  change M x y * N u v = 0 ∨ M x y * N u v = 1
  rcases h x y with h0|h1
  · exact Or.inl (by rw [h0, zero_mul])
  · rw [h1, one_mul]
    exact g u v

theorem kron_product (M : Matrix X Y ℝ) (N : Matrix U V ℝ)
    {I J : Type} [Fintype I] [Fintype J] (A : Matrix Y I ℝ) (B : Matrix V J ℝ)
    [Fintype Y] [Fintype V] :
    Matrix.kronecker (M * A) (N * B) =
      Matrix.kronecker M N * Matrix.kronecker A B :=
  Matrix.mul_kronecker_mul M A N B

theorem rank_kron [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
    (M : Matrix X Y ℝ) (N : Matrix U V ℝ) :
    (Matrix.kronecker M N).rank = M.rank * N.rank := by
  obtain ⟨⟨C,B,he⟩,⟨P,Q,hpq⟩⟩ := rank_factor M
  obtain ⟨⟨D,E,hf⟩,⟨R,S,hrs⟩⟩ := rank_factor N
  apply le_antisymm
  · have eq : Matrix.kronecker M N = Matrix.kronecker C D * Matrix.kronecker B E := by
      exact (congrArg₂ Matrix.kronecker he hf).trans (kron_product C D B E)
    exact (congrArg Matrix.rank eq).le.trans
      ((Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans_eq (by simp)))
  · let Z := Matrix.kronecker P R * Matrix.kronecker M N * Matrix.kronecker Q S
    have heq : Z = 1 := by
      unfold Z
      rw [← kron_product, ← kron_product, hpq, hrs]
      exact Matrix.one_kronecker_one
    calc
      M.rank * N.rank = Z.rank := by rw [heq, Matrix.rank_one]; simp
      _ ≤ (Matrix.kronecker M N).rank :=
        (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

noncomputable def tensorPower (M : Matrix X Y ℝ) (k : ℕ) :
    Matrix (Fin k → X) (Fin k → Y) ℝ :=
  Matrix.of fun x y => ∏ i, M (x i) (y i)

theorem tensor_succ (M : Matrix X Y ℝ) (k : ℕ) :
    tensorPower M (k + 1) =
      (Matrix.kronecker M (tensorPower M k)).submatrix
        (Fin.consEquiv (fun _ => X)).symm (Fin.consEquiv (fun _ => Y)).symm := by
  ext x y
  simp only [tensorPower, Matrix.of_apply, Matrix.submatrix_apply,
    Fin.consEquiv_symm_apply, Matrix.kronecker, Matrix.kroneckerMap_apply]
  exact Fin.prod_univ_succ _

theorem rank_tensorPower [Fintype X] [Fintype Y] (M : Matrix X Y ℝ) (k : ℕ) :
    (tensorPower M k).rank = M.rank ^ k := by
  induction k with
  | zero =>
    let e : (Fin 0 → X) ≃ (Fin 0 → Y) := Equiv.ofUnique _ _
    have eq : tensorPower M 0 = (1 : Matrix (Fin 0 → Y) (Fin 0 → Y) ℝ).submatrix e
        (Equiv.refl _) := by
      ext x y
      simp [tensorPower, Matrix.one_apply, Subsingleton.elim (e x) y]
    rw [eq, Matrix.rank_submatrix, Matrix.rank_one]
    simp
  | succ k ih =>
    rw [tensor_succ, Matrix.rank_submatrix, rank_kron, ih, pow_succ']

end LogRankSignedRectangleAndTensorSystems
