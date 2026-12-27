module
public import LehmerHedgehogAndHankelSystems.LhhDworkMixtures

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace LehmerHedgehogAndHankelSystems

open PowerSeries Finset

noncomputable section

variable (q : ℕ) [hq : Fact q.Prime]

lemma hankel_degree_total (m : ℕ) (σ : Equiv.Perm (Fin m)) :
    ∑ i, hankelIndex σ i = m * (m - 1) := by
  unfold hankelIndex
  rw [sum_add_distrib, Equiv.sum_comp σ Fin.val, ← mul_two]
  exact (congrArg (· * 2) (Fin.sum_univ_eq_sum_range (fun i : ℕ => i) m)).trans
    (sum_range_id_mul_two m)

/-- Legendre's strict inequality saves one at each of the N positive row indices. -/
theorem factorial_hankel_bound (N : ℕ) (σ : Equiv.Perm (Fin (N + 1))) :
    (q - 1) * (∑ i, multiplicity q (hankelIndex σ i).factorial) ≤ N ^ 2 := by
  let w (i : Fin (N+1)) := (q - 1) * multiplicity q (hankelIndex σ i).factorial
  have h0 : w 0 ≤ hankelIndex σ 0 := by
    unfold w
    by_cases h : hankelIndex σ 0 = 0
    · simp [h]
    exact (sub_one_mul_multiplicity_factorial_lt_of_ne_zero q h).le
  have hpos (i : Fin N) : w i.succ + 1 ≤ hankelIndex σ i.succ := by
    exact sub_one_mul_multiplicity_factorial_lt_of_ne_zero q
      (by unfold hankelIndex; rw [Fin.val_succ]; omega)
  have hs : (∑ i, w i) + N ≤ ∑ i, hankelIndex σ i := by
    have hb := sum_le_sum (s := univ) (fun i _ => hpos i)
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hb
    rw [Fin.sum_univ_succ w, Fin.sum_univ_succ (hankelIndex σ), add_assoc]
    exact Nat.add_le_add h0 hb
  rw [hankel_degree_total, Nat.add_sub_cancel, add_mul, one_mul] at hs
  rw [mul_sum, sq]
  exact Nat.le_of_add_le_add_right hs

lemma valuation_sum_scaled_bound {ι : Type*} (s : Finset ι) (f : ι → ℚ) (b : ℤ)
    (h : ∀ i ∈ s, f i ≠ 0 → b ≤ ((q : ℤ) - 1) * padicValRat q (f i))
    (hn : ∑ i ∈ s, f i ≠ 0) :
    b ≤ ((q : ℤ) - 1) * padicValRat q (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (hn sum_empty).elim
  | @insert a s ha ih =>
    rw [sum_insert ha] at hn ⊢
    by_cases hz : f a = 0
    · rw [hz, zero_add] at hn ⊢
      exact ih (fun i hi => h i (mem_insert_of_mem hi)) hn
    have hu := h a (mem_insert_self _ _) hz
    by_cases he : ∑ i ∈ s, f i = 0
    · rw [he, add_zero]
      exact hu
    have hp : 0 ≤ (q : ℤ) - 1 := by exact sub_nonneg.mpr (by exact_mod_cast hq.out.one_le)
    apply le_trans _ (mul_le_mul_of_nonneg_left (padicValRat.min_le_padicValRat_add hn) hp)
    rw [mul_min_of_nonneg _ _ hp]
    exact le_min hu (ih (fun i hi => h i (mem_insert_of_mem hi)) he)

theorem rational_hankel_lower (a : ℕ → ℚ)
    (hv : ∀ k, -(multiplicity q k.factorial : ℤ) ≤ padicValRat q (a k)) (N : ℕ) :
    let H : Matrix (Fin (N+1)) (Fin (N+1)) ℚ := fun i j => a (i.val + j.val)
    H.det ≠ 0 → -(N : ℤ)^2 ≤ ((q : ℤ) - 1) * padicValRat q H.det := by
  intro H
  rw [Matrix.det_apply' H]
  apply valuation_sum_scaled_bound q univ (signedHankelTerm a)
  intro σ _ hs
  rw [signedHankelTerm_val q a σ hs]
  have ht : (↑((q - 1) * (∑ i, multiplicity q (hankelIndex σ i).factorial)) : ℤ) ≤ (N : ℤ)^2 := by
    exact_mod_cast factorial_hankel_bound q N σ
  apply le_trans (neg_le_neg ht)
  rw [Nat.cast_mul, Nat.cast_sub hq.out.one_le, Nat.cast_one, Nat.cast_sum, ← mul_neg,
    ← sum_neg_distrib]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hv _)
    (sub_nonneg.mpr (by exact_mod_cast hq.out.one_le))

/-- Equality in the universal lower estimate occurs arbitrarily far out
on the sequence of nonzero principal determinants. -/
theorem residue_hankel_optimal {F : PowerSeries ℚ} {a b : ℤ}
    (h : exponentialResidues q F a b) (ha : (a : ZMod q) ≠ 0) (hb : (b : ZMod q) ≠ 0) :
    let D := fun N : ℕ => Matrix.det (n := Fin (N+1)) (R := ℚ)
      (fun i j => coeff (i.val + j.val) F)
    (∀ N, D N ≠ 0 → -(N : ℤ)^2 ≤ ((q : ℤ) - 1) * padicValRat q (D N)) ∧
      ∀ L : ℕ, ∃ N ≥ L, D N ≠ 0 ∧ ((q : ℤ) - 1) * padicValRat q (D N) = -(N : ℤ)^2 := by
  intro D
  refine ⟨rational_hankel_lower q _ (residue_valuation_bound q h), ?_⟩
  intro L
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (L + 1) hq.out.one_lt
  have hr' : 0 < r := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, pow_zero] at hr
    omega
  let N := q ^ r - 1
  have hm : N + 1 = q ^ r := Nat.sub_add_cancel (pow_pos hq.out.pos r)
  have hx := residue_hankel_loss q h ha hb hr' hm
  refine ⟨N, by omega, hx.1, ?_⟩
  exact hx.2.trans (by rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right])

#print axioms hankel_degree_total
#print axioms factorial_hankel_bound
#print axioms valuation_sum_scaled_bound
#print axioms rational_hankel_lower
#print axioms residue_hankel_optimal

end
end LehmerHedgehogAndHankelSystems

