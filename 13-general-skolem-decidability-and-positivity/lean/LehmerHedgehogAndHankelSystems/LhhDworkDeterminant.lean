module
public import LehmerHedgehogAndHankelSystems.LhhDworkExtremal
public import LehmerHedgehogAndHankelSystems.LhhDworkOtherPlaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace LehmerHedgehogAndHankelSystems

open PowerSeries Finset

noncomputable section

variable (q : ℕ) [hq : Fact q.Prime]

lemma valuation_product {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hne : ∏ i ∈ s, f i ≠ 0) :
    padicValRat q (∏ i ∈ s, f i) = ∑ i ∈ s, padicValRat q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, mul_ne_zero_iff] at hne
    rw [prod_insert ha, sum_insert ha, padicValRat.mul hne.1 hne.2, ih hne.2]

lemma valuation_sum_strict {ι : Type*} (s : Finset ι) (f : ι → ℚ) {b : ℤ}
    (h : ∀ i ∈ s, f i ≠ 0 → b < padicValRat q (f i)) (hn : ∑ i ∈ s, f i ≠ 0) :
    b < padicValRat q (∑ i ∈ s, f i) := by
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
    exact lt_of_lt_of_le (lt_min hu (ih (fun i hi => h i (mem_insert_of_mem hi)) he))
      (padicValRat.min_le_padicValRat_add hn)

lemma valuation_sum_unique {ι : Type*} [Fintype ι] (a : ι) (f : ι → ℚ) {b : ℤ}
    (ha : f a ≠ 0) (he : padicValRat q (f a) = b)
    (h : ∀ i, i ≠ a → f i ≠ 0 → b < padicValRat q (f i)) :
    ∑ i, f i ≠ 0 ∧ padicValRat q (∑ i, f i) = b := by
  classical
  rw [← add_sum_erase univ f (mem_univ a)]
  by_cases hz : ∑ i ∈ univ.erase a, f i = 0
  · rw [hz, add_zero]
    exact ⟨ha, he⟩
  have hs := valuation_sum_strict q _ f (fun i hi => h i (mem_erase.mp hi).1) hz
  have hn : f a + ∑ i ∈ univ.erase a, f i ≠ 0 := by
    intro hd
    rw [eq_neg_of_add_eq_zero_left hd, padicValRat.neg] at he
    exact hs.ne he.symm
  exact ⟨hn, (padicValRat.add_eq_of_lt hn ha hz (he.trans_lt hs)).trans he⟩

variable {m : ℕ}

def signedHankelTerm (a : ℕ → ℚ) (σ : Equiv.Perm (Fin m)) : ℚ :=
  (↑(σ.sign : ℤ) : ℚ) * ∏ i, a (hankelIndex σ i)

lemma signedHankelTerm_ne (a : ℕ → ℚ) (σ : Equiv.Perm (Fin m)) :
    signedHankelTerm a σ ≠ 0 ↔ ∀ i, a (hankelIndex σ i) ≠ 0 := by
  rcases Int.units_eq_one_or σ.sign with h | h <;> simp [signedHankelTerm, h, prod_ne_zero_iff]

lemma signedHankelTerm_val (a : ℕ → ℚ) (σ : Equiv.Perm (Fin m))
    (h : signedHankelTerm a σ ≠ 0) :
    padicValRat q (signedHankelTerm a σ) = ∑ i, padicValRat q (a (hankelIndex σ i)) := by
  have hn : ∏ i, a (hankelIndex σ i) ≠ 0 := right_ne_zero_of_mul h
  rw [← valuation_product q _ _ hn]
  rcases Int.units_eq_one_or σ.sign with he | he <;> simp [signedHankelTerm, he]

/-- For dimension m = q^r the determinant loses precisely the denominator
forced by the single permutation i ↦ -i mod m. -/
theorem hankel_prime_power_val_at (a : ℕ → ℚ)
    (hv : ∀ k, -(multiplicity q k.factorial : ℤ) ≤ padicValRat q (a k))
    (he : ∀ k, k = 0 ∨ k = m → a k ≠ 0 ∧ padicValRat q (a k) = -(multiplicity q k.factorial : ℤ))
    {r : ℕ} (hr : 0 < r) (hm : m = q ^ r) :
    let M : Matrix (Fin m) (Fin m) ℚ := fun i j => a (i.val + j.val)
    M.det ≠ 0 ∧ padicValRat q M.det = -(((m - 1) * multiplicity q m.factorial : ℕ) : ℤ) := by
  intro M
  rw [Matrix.det_apply' M]
  have : NeZero m := ⟨by rw [hm]; exact pow_ne_zero r hq.out.ne_zero⟩
  let τ := Equiv.neg (Fin m)
  have hd (i : Fin m) : hankelIndex τ i = 0 ∨ hankelIndex τ i = m := by
    rw [show τ = _ by rfl, hankelIndex_neg]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hn : signedHankelTerm a τ ≠ 0 :=
    (signedHankelTerm_ne a τ).mpr fun i => (he _ (hd i)).1
  refine valuation_sum_unique q τ (signedHankelTerm a) hn ?_ ?_
  · rw [signedHankelTerm_val q a τ hn, ← hankel_neg_cost, Nat.cast_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => (he _ (hd i)).2
  intro σ hσ hs
  rw [signedHankelTerm_val q a σ hs]
  have hc := hankel_unique_factorial_cost q hr hm hσ
  apply lt_of_lt_of_le (neg_lt_neg (Int.ofNat_lt.mpr hc))
  rw [Nat.cast_sum, ← sum_neg_distrib]
  exact sum_le_sum fun i _ => hv _

theorem hankel_prime_power_val (a : ℕ → ℚ)
    (hv : ∀ k, -(multiplicity q k.factorial : ℤ) ≤ padicValRat q (a k))
    (he : ∀ k, q ∣ k → a k ≠ 0 ∧ padicValRat q (a k) = -(multiplicity q k.factorial : ℤ))
    {r : ℕ} (hr : 0 < r) (hm : m = q ^ r) :
    let M : Matrix (Fin m) (Fin m) ℚ := fun i j => a (i.val + j.val)
    M.det ≠ 0 ∧ padicValRat q M.det = -(((m - 1) * multiplicity q m.factorial : ℕ) : ℤ) := by
  apply hankel_prime_power_val_at q a hv _ hr hm
  rintro k (rfl|rfl)
  · exact he _ (dvd_zero q)
  · exact he _ (hm.symm ▸ dvd_pow_self q hr.ne')

lemma formalExponential_val_lower {U : PowerSeries ℚ} (hu : constantCoeff U = 0)
    {T : PowerSeries ℤ_[q]} (he : PowerSeries.map (algebraMap ℚ ℚ_[q]) U = toPadicSeries q T)
    (n : ℕ) :
    -(multiplicity q n.factorial : ℤ) ≤ padicValRat q (coeff n (formalExponential U)) := by
  by_cases ha : coeff n (formalExponential U) = 0
  · rw [ha, padicValRat.zero]
    omega
  have hc : (↑(clearedExpCoeff U n) : ℚ_[q]) = ↑(clearedExpCoeff T n) := by
    change algebraMap ℚ ℚ_[q] _ = algebraMap ℤ_[q] ℚ_[q] _
    rw [clearedExpCoeff_map, he, clearedExpCoeff_map]
    rfl
  have hv : 0 ≤ padicValRat q (clearedExpCoeff U n) := by
    rw [← Padic.valuation_ratCast, hc]
    exact PadicInt.valuation_coe_nonneg
  rw [clearedExpCoeff_eq hu, padicValRat.mul (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) ha,
    padicValRat.of_nat] at hv
  omega

theorem exponential_hankel_exact {U : PowerSeries ℚ} (hu : constantCoeff U = 0)
    {T : PowerSeries ℤ_[q]} (ht : constantCoeff T = 0)
    (he : PowerSeries.map (algebraMap ℚ ℚ_[q]) U = toPadicSeries q T)
    (hu1 : PadicInt.toZMod (coeff 1 T) ≠ 0) {r : ℕ} (hr : 0 < r) (hm : m = q ^ r) :
    let M : Matrix (Fin m) (Fin m) ℚ := fun i j => coeff (i.val + j.val) (formalExponential U)
    M.det ≠ 0 ∧ padicValRat q M.det = -(((m - 1) * multiplicity q m.factorial : ℕ) : ℤ) :=
  hankel_prime_power_val q _ (formalExponential_val_lower q hu he)
    (fun _ hn => exponential_other_place q hu ht he hu1 hn) hr hm

theorem artinHasse_hankel_exact {p : ℕ} [Fact p.Prime] (h : q ≠ p)
    {r : ℕ} (hr : 0 < r) (hm : m = q ^ r) :
    let M : Matrix (Fin m) (Fin m) ℚ := fun i j => coeff (i.val + j.val) (artinHasse p)
    M.det ≠ 0 ∧ padicValRat q M.det = -(((m - 1) * multiplicity q m.factorial : ℕ) : ℤ) := by
  obtain ⟨T, ht, h1, he⟩ := artinHasseLog_q_lift q h
  exact exponential_hankel_exact q (artinHasseLog_zero p) ht he
    (by rw [h1, map_one]; exact one_ne_zero) hr hm

#print axioms valuation_product
#print axioms valuation_sum_strict
#print axioms valuation_sum_unique
#print axioms signedHankelTerm_ne
#print axioms signedHankelTerm_val
#print axioms hankel_prime_power_val_at
#print axioms hankel_prime_power_val
#print axioms formalExponential_val_lower
#print axioms exponential_hankel_exact
#print axioms artinHasse_hankel_exact

end
end LehmerHedgehogAndHankelSystems

