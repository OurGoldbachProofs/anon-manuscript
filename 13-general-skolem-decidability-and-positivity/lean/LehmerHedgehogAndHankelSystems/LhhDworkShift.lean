module
public import LehmerHedgehogAndHankelSystems.LhhDworkSharp

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace LehmerHedgehogAndHankelSystems

open PowerSeries Finset

noncomputable section

variable {m : ℕ}

lemma shifted_indices_total (σ : Equiv.Perm (Fin m)) :
    ∑ i, (hankelIndex σ i + 1) = m * m := by
  rw [sum_add_distrib, hankel_degree_total, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  cases m with
  | zero => simp
  | succ m => rw [Nat.add_sub_cancel, ← mul_add]

lemma shifted_indices_nondvd {σ : Equiv.Perm (Fin m)} (h : σ ≠ Fin.revPerm) :
    ∃ i, ¬m ∣ hankelIndex σ i + 1 := by
  by_contra! hd
  apply h
  ext i
  have he := Nat.eq_of_dvd_of_lt_two_mul (Nat.succ_ne_zero _) (hd i)
    (by unfold hankelIndex; omega)
  rw [Fin.revPerm_apply, Fin.val_rev]
  unfold hankelIndex at he
  omega

lemma shifted_floor_comparison (σ : Equiv.Perm (Fin m)) {d : ℕ} (hd : d ∣ m)
    (hd' : 0 < d) :
    (∑ i, (hankelIndex σ i + 1) / d) ≤ m * (m / d) := by
  apply Nat.le_of_mul_le_mul_left _ hd'
  rw [mul_left_comm d m, Nat.mul_div_cancel' hd, ← shifted_indices_total σ, mul_sum]
  exact sum_le_sum fun i _ => Nat.mul_div_le _ _

lemma shifted_floor_strict {σ : Equiv.Perm (Fin m)} (h : σ ≠ Fin.revPerm) :
    (∑ i, (hankelIndex σ i + 1) / m) < m * (m / m) := by
  apply Nat.lt_of_mul_lt_mul_left (a := m)
  rw [← mul_assoc, mul_assoc, Nat.mul_div_cancel' (dvd_refl _), ← shifted_indices_total σ, mul_sum]
  obtain ⟨i, hi⟩ := shifted_indices_nondvd h
  exact sum_lt_sum (fun j _ => Nat.mul_div_le _ _)
    ⟨i, mem_univ _, Nat.mul_div_lt_iff_not_dvd.mpr hi⟩

variable (q : ℕ) [hq : Fact q.Prime]

theorem shifted_hankel_unique_cost {r : ℕ} (hr : 0 < r)
    (hm : m = q ^ r) {σ : Equiv.Perm (Fin m)} (h : σ ≠ Fin.revPerm) :
    (∑ i, multiplicity q (hankelIndex σ i + 1).factorial) < m * multiplicity q m.factorial := by
  have hx (i : Fin m) :
      multiplicity q (hankelIndex σ i + 1).factorial =
        ∑ j ∈ Ico 1 (r + 1), (hankelIndex σ i + 1) / q ^ j := by
    apply multiplicity_factorial
    apply Nat.log_lt_of_lt_pow (Nat.succ_ne_zero _)
    rw [pow_succ, ← hm]
    have ht := Nat.mul_le_mul_left m hq.out.two_le
    unfold hankelIndex
    omega
  have hm' : Nat.log q m < r + 1 := by rw [hm, Nat.log_pow hq.out.one_lt]; exact Nat.lt_succ_self _
  simp_rw [hx]
  rw [sum_comm, multiplicity_factorial hm', mul_sum]
  refine sum_lt_sum (fun j hj => shifted_floor_comparison σ ?_ (pow_pos hq.out.pos _))
    ⟨r, mem_Ico.mpr ⟨hr, r.lt_succ_self⟩, ?_⟩
  · rw [hm]
    exact pow_dvd_pow q (Nat.le_of_lt_succ (mem_Ico.mp hj).2)
  rw [← hm]
  exact shifted_floor_strict h

theorem shifted_prime_power_val (a : ℕ → ℚ)
    (hv : ∀ k, -(multiplicity q k.factorial : ℤ) ≤ padicValRat q (a k))
    (he : a m ≠ 0 ∧ padicValRat q (a m) = -(multiplicity q m.factorial : ℤ))
    {r : ℕ} (hr : 0 < r) (hm : m = q ^ r) :
    let M : Matrix (Fin m) (Fin m) ℚ := fun i j => a (i.val + j.val + 1)
    M.det ≠ 0 ∧ padicValRat q M.det = -((m * multiplicity q m.factorial : ℕ) : ℤ) := by
  intro M
  rw [Matrix.det_apply' M]
  let b := fun k => a (k + 1)
  let τ : Equiv.Perm (Fin m) := Fin.revPerm
  have hd (i : Fin m) : b (hankelIndex τ i) = a m := by
    unfold b hankelIndex τ
    rw [Fin.revPerm_apply, Fin.val_rev, add_assoc, Nat.sub_add_cancel i.isLt]
  have hn : signedHankelTerm b τ ≠ 0 :=
    (signedHankelTerm_ne b τ).mpr fun i => (hd i).trans_ne he.1
  refine valuation_sum_unique q τ (signedHankelTerm b) hn ?_ ?_
  · rw [signedHankelTerm_val q b τ hn]
    simp_rw [hd, he.2]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg, Nat.cast_mul]
  intro σ hσ hs
  rw [signedHankelTerm_val q b σ hs]
  have hc := shifted_hankel_unique_cost q hr hm hσ
  apply lt_of_lt_of_le (neg_lt_neg (Int.ofNat_lt.mpr hc))
  rw [Nat.cast_sum, ← sum_neg_distrib]
  exact sum_le_sum fun i _ => hv _

/-- One shift removes the condition on the constant coefficient, so this
also treats differences of exponential series. -/
theorem shifted_residue_hankel_loss {F : PowerSeries ℚ} {a b : ℤ}
    (h : exponentialResidues q F a b) (hb : (b : ZMod q) ≠ 0)
    {r : ℕ} (hr : 0 < r) (hm : m = q ^ r) :
    let H : Matrix (Fin m) (Fin m) ℚ := fun i j => coeff (i.val + j.val + 1) F
    H.det ≠ 0 ∧ ((q : ℤ) - 1) * padicValRat q H.det = -(m : ℤ) * ((m : ℤ) - 1) := by
  obtain ⟨z, hz, _, hz1⟩ := h m
  have hv := (hz1 r hr hm).trans_ne hb
  obtain ⟨hne, he⟩ := padicValRat_of_unit_residue q hz hv
  have hc := right_ne_zero_of_mul hne
  rw [padicValRat.mul (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) hc, padicValRat.of_nat] at he
  have hx := shifted_prime_power_val q (fun n => coeff n F)
    (residue_valuation_bound q h) ⟨hc, by omega⟩ hr hm
  have hm' : 1 ≤ m := hm.symm ▸ pow_pos hq.out.pos r
  have cost : ((q : ℤ) - 1) * multiplicity q m.factorial = (m : ℤ) - 1 := by
    have hu : (q - 1) * multiplicity q m.factorial = m - 1 := by
      rw [hm, prime_power_factorial_cost]
    rw [← Nat.cast_one (R := ℤ), ← Nat.cast_sub hq.out.one_le, ← Nat.cast_mul, hu, Nat.cast_sub hm']
  intro H
  refine ⟨hx.1, ?_⟩
  have hh : padicValRat q H.det = -((m * multiplicity q m.factorial : ℕ) : ℤ) := hx.2
  rw [hh, Nat.cast_mul, mul_neg, mul_left_comm, cost, neg_mul]

#print axioms shifted_indices_total
#print axioms shifted_indices_nondvd
#print axioms shifted_floor_comparison
#print axioms shifted_floor_strict
#print axioms shifted_hankel_unique_cost
#print axioms shifted_prime_power_val
#print axioms shifted_residue_hankel_loss

end
end LehmerHedgehogAndHankelSystems

