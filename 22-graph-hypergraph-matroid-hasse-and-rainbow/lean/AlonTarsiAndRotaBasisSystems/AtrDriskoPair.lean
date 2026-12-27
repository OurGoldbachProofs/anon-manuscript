import AlonTarsiAndRotaBasisSystems.AtrDriskoRegular

/-!
# Extracting two symbols

The determinant power splits into two signed permutations and a residual
cover sum. The first permutation may be normalized by relabelling all
columns. The residual signed count is invariant under simultaneous
permutation of rows and columns.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Atr.Drisko

noncomputable section

variable {n m : ℕ}

/-- A row after the two indicated positions have been removed. -/
def remaining (a b : Fin n) : Finset (Fin n) := (Finset.univ.erase a).erase b

theorem mem_remaining {a b j : Fin n} : j ∈ remaining a b ↔ j ≠ b ∧ j ≠ a := by
  simp [remaining]

theorem remaining_card {a b : Fin (m + 2)} (h : b ≠ a) : (remaining a b).card = m := by
  rw [remaining, Finset.card_erase_of_mem (by simp [h]),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  rfl

theorem remaining_diag (a : Fin (m + 2)) : (remaining a a).card = m + 1 := by
  rw [remaining, Finset.erase_idem, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]
  rfl

def holes (σ τ : Equiv.Perm (Fin n)) (i : Fin n) := remaining (σ i) (τ i)

theorem transpose_holes (σ τ : Equiv.Perm (Fin n)) (j : Fin n) :
    col (holes σ τ) j = holes σ.symm τ.symm j := by
  ext i
  simp [col, holes, mem_remaining, Equiv.eq_symm_apply, eq_comm]

theorem row_remaining (a b : Fin n) (s : Fin n → Bool) :
    row ℤ (remaining a b) s =
      Atr.Glynn.weight ℤ s * Atr.Glynn.bit ℤ (s a) * Atr.Glynn.bit ℤ (s b) := by
  have h (k : Fin n) : Atr.Glynn.bit ℤ (s k) =
      ∏ i, if k = i then Atr.Glynn.bit ℤ (s i) else 1 :=
    (Fintype.prod_ite_eq k (fun i => Atr.Glynn.bit ℤ (s i))).symm
  rw [row, Atr.Glynn.weight, h a, h b, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases s i <;> simp [mem_remaining, Atr.Glynn.bit]
  grind

def pair (m : ℕ) (σ τ : Equiv.Perm (Fin n)) : ℤ :=
  (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) * coversSum m (holes σ τ)

theorem pair_expand (m : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    pair m σ τ =
      ∑ b : Fin n → Fin n → Bool, (∏ i, Atr.Glynn.weight ℤ (b i)) *
        (((Equiv.Perm.sign σ : ℤ) * ∏ i, Atr.Glynn.bit ℤ (b i (σ i))) *
         ((Equiv.Perm.sign τ : ℤ) * ∏ i, Atr.Glynn.bit ℤ (b i (τ i))) *
         (Atr.Glynn.board ℤ b).det ^ m) := by
  have hc := coversSum_cast (R := ℤ) m (holes σ τ)
  rw [Int.cast_id] at hc
  rw [pair, hc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp_rw [holes, row_remaining, Finset.prod_mul_distrib]
  ac_rfl

/-- Two arbitrary slots of the integer coefficient, separated before reduction. -/
theorem decompose (m : ℕ) :
    Atr.Glynn.coefficient (m + 2) =
      ∑ σ : Equiv.Perm (Fin (m + 2)), ∑ τ, pair m σ τ := by
  have hd := Atr.Glynn.mask_det (R := ℤ) (m + 2)
  rw [Int.cast_id] at hd
  rw [← hd]
  simp_rw [pair_expand]
  conv_rhs =>
    enter [2, σ]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [pow_add, mul_comm (_ ^ m), pow_two, ← Finset.sum_mul_sum]
  have hu : (Atr.Glynn.board ℤ b).det =
      ∑ σ : Equiv.Perm (Fin (m + 2)),
        (Equiv.Perm.sign σ : ℤ) * ∏ i, Atr.Glynn.bit ℤ (b i (σ i)) := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    simp only [Int.cast_id]
    rfl
  rw [hu]

theorem relabel_sign (r c σ : Equiv.Perm (Fin n)) :
    (Equiv.Perm.sign (r.equivCongr c σ) : ℤ) =
      ((Equiv.Perm.sign c * Equiv.Perm.sign r : ℤˣ) : ℤ) * (Equiv.Perm.sign σ : ℤ) := by
  have he : r.equivCongr c σ = c * σ * r⁻¹ := by
    ext i
    rfl
  rw [he, map_mul, map_mul, Equiv.Perm.sign_inv]
  simp only [Units.val_mul]
  ac_rfl

theorem sign_even {k : ℕ} (h : Even k) (u : ℤˣ) : (u : ℤ) ^ k = 1 := by
  rcases Int.units_eq_one_or u with h₁ | h₁
  · rw [h₁, Units.val_one, one_pow]
  · rw [h₁, Units.val_neg, Units.val_one, h.neg_one_pow]

/-- A change of row and column labels preserves the residual count in even degree. -/
theorem coversSum_relabel (hm : Even m) (r c : Equiv.Perm (Fin n))
    (T U : Fin n → Finset (Fin n)) (ht : ∀ i j, j ∈ T i ↔ c j ∈ U (r i)) :
    coversSum m T = coversSum m U := by
  classical
  let E := Equiv.piCongrRight (fun _ : Fin m => r.equivCongr c)
  unfold coversSum
  refine Fintype.sum_equiv E _ _ fun σ => ?_
  have hE (j : Fin m) (i : Fin n) : E σ j (r i) = c (σ j i) := by
    change r.equivCongr c (σ j) (r i) = _
    rw [Equiv.equivCongr_apply_apply, Equiv.symm_apply_apply]
  have he : (∀ i, Covers (T i) (fun j => σ j i)) ↔
      (∀ i, Covers (U i) (fun j => E σ j i)) := by
    refine r.forall_congr fun i => c.forall_congr fun j => ?_
    simp only [ht, hE, EmbeddingLike.apply_eq_iff_eq]
  simp only [he]
  split
  · change _ = ∏ j, (Equiv.Perm.sign (r.equivCongr c (σ j)) : ℤ)
    simp_rw [relabel_sign]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      sign_even hm, one_mul]
  · rfl

theorem pair_relabel (hm : Even m) (r c σ τ : Equiv.Perm (Fin n)) :
    pair m σ τ = pair m (r.equivCongr c σ) (r.equivCongr c τ) := by
  have he := coversSum_relabel hm r c (holes σ τ)
    (holes (r.equivCongr c σ) (r.equivCongr c τ)) (by
      intro i j
      simp [holes, mem_remaining, Equiv.equivCongr_apply_apply])
  rw [pair, pair, he, relabel_sign, relabel_sign, mul_mul_mul_comm, ← sq,
    sign_even (show Even 2 from ⟨1, rfl⟩), one_mul]

theorem normalize (hm : Even m) :
    Atr.Glynn.coefficient (m + 2) =
      (m + 2).factorial * ∑ τ : Equiv.Perm (Fin (m + 2)), pair m 1 τ := by
  have h (σ : Equiv.Perm (Fin (m + 2))) :
      (∑ τ, pair m σ τ) = ∑ τ : Equiv.Perm (Fin (m + 2)), pair m 1 τ := by
    let r : Equiv.Perm (Fin (m + 2)) := 1
    have he : r.equivCongr σ.symm σ = 1 := by
      exact Equiv.ext (fun i => σ.symm_apply_apply i)
    refine Fintype.sum_equiv (r.equivCongr σ.symm) _ _ fun τ => ?_
    rw [pair_relabel hm r σ.symm σ τ, he]
  rw [decompose]
  simp_rw [h]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

theorem pair_conjugate (hm : Even m) (r τ : Equiv.Perm (Fin n)) :
    pair m 1 τ = pair m 1 (r.permCongr τ) := by
  have he : r.equivCongr r (1 : Equiv.Perm (Fin n)) = 1 := by
    exact Equiv.ext (fun i => r.apply_symm_apply i)
  rw [pair_relabel hm r r 1 τ, he]
  rfl

theorem pair_collision {τ : Equiv.Perm (Fin (m + 2))} (i : Fin (m + 2)) (h : τ i = i) :
    pair m 1 τ = 0 := by
  have hh : m < (holes 1 τ i).card := by
    rw [holes, h, Equiv.Perm.one_apply, remaining_diag]
    exact Nat.lt_succ_self m
  rw [pair, coversSum_zero _ i hh, mul_zero]

end

end Atr.Drisko
