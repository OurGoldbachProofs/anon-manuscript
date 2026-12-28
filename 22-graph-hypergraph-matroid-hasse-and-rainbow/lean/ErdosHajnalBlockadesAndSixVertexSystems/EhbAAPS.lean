import ErdosHajnalBlockadesAndSixVertexSystems.EhbAGrid

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {U W : Type} {H : SimpleGraph U} {J : SimpleGraph W} {k l : ℕ}

/-- Polynomial degree for substituting into an outer graph of order `h`. -/
def substDegree (h k l : ℕ) : ℕ :=
  (k + 1) + ((k + 1) * h + l + 1)

theorem substDegree_pos (h k l : ℕ) : 0 < substDegree h k l := by
  unfold substDegree
  omega

theorem grid_width {d : ℕ} (hd : 1 < d) (k : ℕ) : d ^ k + 1 ≤ d ^ (k + 1) :=
  Nat.pow_lt_pow_right hd (Nat.lt_succ_self k)

theorem grid_height {d : ℕ} (hd : 1 < d) (h k l : ℕ) :
    (d ^ k + 1) ^ h * d ^ l < d ^ ((k + 1) * h + l + 1) := by
  calc
    _ ≤ (d ^ (k + 1)) ^ h * d ^ l :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (grid_width hd k) _)
    _ = d ^ ((k + 1) * h + l) := by rw [pow_add d ((k + 1) * h), pow_mul]
    _ < _ := Nat.pow_lt_pow_right hd (Nat.lt_succ_self _)

/-- Alon–Pach–Solymosi substitution with an explicit integer degree.
There is no minimum order restriction. The order-zero and order-one cases
are handled separately from the transversal argument. -/
theorem polynomial_subst [Fintype U] (a : U)
    (hH : PolynomialEH H k) (hJ : PolynomialEH J l) :
    PolynomialEH (subst H a J) (substDegree (Fintype.card U) k l) := by
  intro V inst G hf
  by_cases ht : Fintype.card V ≤ 1
  · exact small_order_power G ht _
  have hd := homNum_two G (lt_of_not_ge ht)
  by_contra! hn
  let b := homNum G ^ ((k + 1) * Fintype.card U + l + 1)
  have hg : Fintype.card (Fin (homNum G ^ k + 1) × Fin b) ≤ Fintype.card V := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    unfold substDegree at hn
    rw [pow_add] at hn
    exact (Nat.mul_le_mul_right b (grid_width hd k)).trans hn.le
  obtain ⟨grid⟩ := Function.Embedding.nonempty_of_card_le hg
  exact hf (grid_subst a hH hJ grid (Nat.lt_succ_self _) (grid_height hd _ _ _))

theorem ehWith_subst [Fintype U] (a : U) {c d : ℝ}
    (hH : HasEHWith H c) (hJ : HasEHWith J d)
    (hk : 0 < k) (hl : 0 < l) (hc : c⁻¹ ≤ k) (hd : d⁻¹ ≤ l) :
    HasEHWith (subst H a J) (substDegree (Fintype.card U) k l : ℝ)⁻¹ :=
  (ehWith_iff_polynomial (substDegree_pos _ _ _)).mpr
    (polynomial_subst a (polynomial_of_with hH hk hc) (polynomial_of_with hJ hl hd))

theorem eh_subst [Finite U] (a : U) (hH : HasEH H) (hJ : HasEH J) :
    HasEH (subst H a J) := by
  let _ := Fintype.ofFinite U
  obtain ⟨k, _, hk⟩ := eh_iff_polynomial.mp hH
  obtain ⟨l, _, hl⟩ := eh_iff_polynomial.mp hJ
  exact eh_iff_polynomial.mpr ⟨_, substDegree_pos _ _ _, polynomial_subst a hk hl⟩

end Ehb
