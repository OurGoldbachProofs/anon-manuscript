module
public import SymmetricTableauxAndCodingBounds.TabTranspose

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

noncomputable section

namespace SymmetricTableauxAndCodingBounds.Tableau

open Finset

variable {m n : ℕ}

lemma dualInsert_size (B : Fin m → Fin n → Fin 2) :
    size (dualInsert B).1 = ∑ j, ∑ i, (B i j).val := by
  rw [← (dualInsert B).2.1.content_sum]
  simp only [dualContent_P]

lemma dualPair_size (u : DualPair m n) : size u.1 ≤ m*n := by
  have h := dualInsert_size (dualDelete u)
  rw [dualInsert_dualDelete] at h
  rw [h]
  calc
    _ ≤ ∑ _ : Fin n, ∑ _ : Fin m, 1 := by
      refine sum_le_sum fun j _ => sum_le_sum fun i _ => ?_
      exact Nat.le_of_lt_succ (dualDelete u i j).isLt
    _ = _ := by simp [Nat.mul_comm]

abbrev DualFiber (m n d : ℕ) := Σ b : Diagram d, SSYT b.val n × Vertical b.val m

abbrev BoxPairs (m n : ℕ) := Σ d : Fin (m*n+1), DualFiber m n d.val

def dualWiden (u : BoxPairs m n) : DualPair m n := ⟨u.2.1.val,u.2.2⟩

noncomputable def dualClassify (u : DualPair m n) : BoxPairs m n :=
  ⟨⟨size u.1,Nat.lt_succ_of_le (dualPair_size u)⟩, ⟨u.1,u.2.1.valid_shape,rfl⟩,u.2⟩

noncomputable def classifyEquiv (m n : ℕ) : DualPair m n ≃ BoxPairs m n where
  toFun := dualClassify
  invFun := dualWiden
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨d,hd⟩, ⟨a,ha,h⟩,p⟩
    change size a = d at h
    subst d
    rfl

variable {R : Type*} [CommSemiring R] (x : Fin m → R) (y : Fin n → R)

noncomputable def verticalWeight {a : Shape} (T : Vertical a m) (z : Fin m → R) : R :=
  ∏ i, z i ^ T.content i

theorem verticalSum {a : Shape} (ha : Valid a) :
    ∑ T : Vertical a m, verticalWeight T x = schur (conjugate a) x := by
  apply Fintype.sum_equiv (verticalEquiv ha m)
  intro T
  simp only [weight, verticalWeight, vertical_content]

theorem dualInsert_weight (B : Fin m → Fin n → Fin 2) :
    monomialWeight x y (fun i j => (B i j).val) =
      weight (dualInsert B).2.1 y * verticalWeight (dualInsert B).2.2 x := by
  rw [mul_comm]
  simp only [monomialWeight, mul_pow, weight, verticalWeight, dualContent_Q, dualContent_P,
    prod_mul_distrib, prod_pow_eq_pow_sum]
  congr 1
  rw [prod_comm]
  simp only [prod_pow_eq_pow_sum]

theorem dualFiber_sum (d : ℕ) :
    ∑ u : DualFiber m n d, weight u.2.1 y * verticalWeight u.2.2 x =
      ∑ b : Diagram d, schur b.val y * schur (conjugate b.val) x := by
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_prod_type, ← verticalSum x b.property.1, schur, sum_mul]
  simp only [mul_sum]

lemma binomial_expand :
    (∏ i, ∏ j, (1 + x i * y j)) =
      ∑ B : Fin m → Fin n → Fin 2, monomialWeight x y (fun i j => (B i j).val) := by
  have h (a : R) : 1 + a = ∑ k : Fin 2, a ^ k.val := by simp [Fin.sum_univ_two]
  simp only [h, Fintype.prod_sum, monomialWeight]

/-- Dual Cauchy as an exact polynomial identity over every commutative
semiring. Empty alphabets are included. Shapes beyond the rectangle
have a vanishing factor. -/
theorem dual_cauchy :
    (∏ i, ∏ j, (1 + x i * y j)) =
      ∑ d ∈ range (m*n+1), ∑ b : Diagram d, schur b.val y * schur (conjugate b.val) x := by
  rw [binomial_expand]
  calc
    _ = ∑ u : BoxPairs m n, weight u.2.2.1 y * verticalWeight u.2.2.2 x := by
      apply Fintype.sum_equiv ((dualRsk m n).trans (classifyEquiv m n))
      exact dualInsert_weight x y
    _ = _ := by
      rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range]
      exact sum_congr rfl fun d _ => dualFiber_sum x y d.val

end SymmetricTableauxAndCodingBounds.Tableau
