import CondensedApex.HalfConcavity

/-! A countable lower bound on the cost of a diagonal real matrix. -/

noncomputable section
namespace CondensedApex.Half
open CondensedAnalytic.OperatorIdeals.Lower
open Finset

variable {n : ℕ} {v : Vec n} {w : ℕ → ℝ} {X Y : ℕ → Vec n}

lemma proj_diag {P : Rows n n} (h : Orth P) (i : Fin n) :
    0 ≤ P i i ∧ P i i ≤ 1 := by
  have he : mv P (basis i) i = P i i := by
    rw [mv,dotProduct_comm,basis_dot]
  have ha := h.1 (mv P (basis i)) (basis i)
  rw [h.2,dot_self,dotProduct_comm,basis_dot,he] at ha
  have hp : 0 ≤ P i i := ha.symm ▸ sq_nonneg _
  exact ⟨hp,(le_abs_self _).trans ((entry_len _ _).trans (h.row _))⟩

lemma proj_sum (P : Rows n n)
    (he : ∀ i j, HasSum (fun k => X k j * Y k i) (v i ^ 2 * basis i j)) :
    HasSum (fun k => mv P (X k) ⬝ᵥ Y k) (∑ i, P i i * v i ^ 2) := by
  have hi (i : Fin n) : HasSum (fun k => mv P (X k) i * Y k i) (P i i * v i ^ 2) := by
    have h : HasSum (fun k => ∑ j, P i j * (X k j * Y k i))
        (∑ j, P i j * (v i ^ 2 * basis i j)) :=
      hasSum_sum fun j _ => (he i j).mul_left (P i j)
    simp only [basis,mul_ite,mul_zero,mul_one,sum_ite_eq,mem_univ,ite_true] at h
    simpa only [mv,dotProduct,sum_mul,mul_assoc] using h
  exact hasSum_sum fun i _ => hi i

lemma charge (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i) (hs : Summable w)
    (he : ∀ i j, HasSum (fun k => X k j * Y k i) (v i ^ 2 * basis i j))
    (hb : ∀ k, len (X k) * len (Y k) ≤ w k ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    ∑ i, min (v i) t ^ 2 ≤ ∑' i, min (w i) t ^ 2 := by
  classical
  rcases ht.eq_or_lt with h|h
  · subst t; simp [min_eq_right (hv _),min_eq_right (hw _)]
  have hf := Filter.eventually_cofinite.mp (hs.tendsto_cofinite_zero.eventually_lt_const h)
  let s := hf.toFinset
  have hmem (k : ℕ) : k ∈ s ↔ t ≤ w k := by simp [s]
  obtain ⟨P,hP,htr,hzero⟩ := annihilator s X
  have hm : ∑ i, min (v i) t ^ 2 ≤ ∑ i, (P i i * v i ^ 2 + (1-P i i)*t^2) := by
    refine sum_le_sum fun i _ => ?_
    obtain ⟨h₀,h₁⟩ := proj_diag hP i
    have h₂ := le_min (hv i) ht
    have hx := pow_le_pow_left₀ h₂ (min_le_left (v i) t) 2
    have hy := pow_le_pow_left₀ h₂ (min_le_right (v i) t) 2
    nlinarith only [mul_le_mul_of_nonneg_left hx h₀,
      mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr h₁)]
  have hs' : HasSum (fun k => if k ∈ s then t^2 else 0) (s.card * t^2) := by
    have he' : (s.card:ℝ) * t^2 = ∑ k ∈ s, if k ∈ s then t^2 else 0 := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun k hk => (ite_eq_left hk).symm
    rw [he']
    exact hasSum_sum_of_ne_finset_zero (fun k hk => ite_eq_right hk)
  refine hm.trans ?_
  rw [sum_add_distrib,← sum_mul,sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one]
  have htrace : n - ∑ i, P i i ≤ (s.card:ℝ) := by unfold tr at htr; linarith
  refine (add_le_add_right (mul_le_mul_of_nonneg_right htrace (sq_nonneg t)) _).trans ?_
  refine hasSum_le (fun k => ?_) ((proj_sum P he).add hs') (cap_sum hw hs ht).hasSum
  by_cases hk : k ∈ s
  · rw [hzero k hk,zero_dotProduct,ite_eq_left hk,zero_add,min_eq_right ((hmem _).mp hk)]
  rw [ite_eq_right hk,add_zero,min_eq_left (le_of_not_ge (mt (hmem k).mpr hk))]
  exact (le_abs_self _).trans ((cs _ _).trans
    ((mul_le_mul_of_nonneg_right (hP.shorten _) (len_nn _)).trans (hb k)))

theorem diagonal (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i) (hs : Summable w)
    (he : ∀ i j, HasSum (fun k => X k j * Y k i) (v i ^ 2 * basis i j))
    (hb : ∀ k, len (X k) * len (Y k) ≤ w k ^ 2) :
    ∑ i, v i ≤ ∑' k, w k :=
  capped hv hw hs fun _ ht => charge hv hw hs he hb ht

end CondensedApex.Half
