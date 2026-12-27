module
public import EffectiveModularCurvesAndIsogenies.LevelFactors

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace EffectiveModularCurvesAndIsogenies
theorem order_three_local {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    indexFactor p e ≡ ellipticFactor 3 rootsThree p e [MOD 3] := by
  unfold indexFactor ellipticFactor rootsThree
  by_cases h : p = 3
  · subst p
    by_cases k : 2 ≤ e
    · simp only [k, and_self, ↓reduceIte]
      exact Nat.modEq_zero_iff_dvd.mpr
        (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega : e-1 ≠ 0)) _)
    · have : e = 1 := by omega
      subst e
      decide
  simp only [h, false_and, ↓reduceIte]
  by_cases hp1 : p % 3 = 1
  · rw [ite_eq_left hp1]
    have u : p ≡ 1 [MOD 3] := hp1
    simpa using ((u.pow (e-1)).mul (u.add (Nat.ModEq.refl 1)))
  · rw [ite_eq_right hp1]
    have hn : ¬3 ∣ p := by
      intro hd
      have := hp.eq_one_or_self_of_dvd 3 hd
      omega
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (by omega : 3 ∣ p+1) _)

theorem order_three (n : ℕ) (hn : 0 < n) : psi n ≡ nuThree n [MOD 3] := by
  unfold psi nuThree
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => rw [assemble_one, assemble_one]
  | prime_pow p e hp he =>
    rw [assemble_power _ hp he, assemble_power _ hp he]
    exact order_three_local hp he
  | coprime a b ha hb h ia ib =>
    rw [assemble_mul _ (by omega : a ≠ 0) (by omega : b ≠ 0) h,
      assemble_mul _ (by omega : a ≠ 0) (by omega : b ≠ 0) h]
    exact (ia (by omega)).mul (ib (by omega))

def FourLaw (n m u c : ℕ) : Prop :=
  m + u ≡ 2*c [MOD 4] ∧ (1 < n → ¬2 ∣ n → 2 ∣ u ∧ 2 ∣ c)

theorem four_odd {p e : ℕ} (hp : p % 2 = 1) :
    FourLaw (p^e) (indexFactor p e) (ellipticFactor 2 rootsTwo p e) (cuspFactor p e) := by
  have hne : p ≠ 2 := by omega
  have h : p ≡ 1 [MOD 2] := hp
  have hc : 2 ∣ cuspFactor p e := by
    have hh := (h.pow (e/2)).add (h.pow ((e-1)/2))
    simp only [one_pow, Nat.ModEq] at hh
    unfold cuspFactor
    omega
  unfold FourLaw ellipticFactor rootsTwo indexFactor
  simp only [hne, false_and, ↓reduceIte]
  by_cases h1 : p % 4 = 1
  · rw [ite_eq_left h1]
    have ht : p ≡ 1 [MOD 4] := h1
    have ht' := ((ht.pow (e-1)).mul (ht.add (Nat.ModEq.refl 1)))
    simp only [one_pow, one_mul, Nat.ModEq] at ht'
    unfold Nat.ModEq
    omega
  · rw [ite_eq_right h1]
    have ht := dvd_mul_of_dvd_right (by omega : 4 ∣ p+1) (p^(e-1))
    unfold Nat.ModEq
    omega

theorem four_even {e : ℕ} (he : 0 < e) :
    FourLaw (2^e) (indexFactor 2 e) (ellipticFactor 2 rootsTwo 2 e) (cuspFactor 2 e) := by
  by_cases h : e ≤ 2
  · interval_cases e <;> unfold FourLaw indexFactor ellipticFactor rootsTwo cuspFactor <;>
      norm_num [Nat.ModEq]
  have hm := dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega : 2 ≤ e-1)) 3
  have hc := dvd_add (dvd_pow_self 2 (by omega : e/2 ≠ 0))
    (dvd_pow_self 2 (by omega : (e-1)/2 ≠ 0))
  have he' := dvd_pow_self 2 he.ne'
  norm_num [FourLaw, indexFactor, ellipticFactor, cuspFactor, Nat.ModEq, show 2 ≤ e by omega]
  omega

theorem even_product {m u c m' u' c' : ℕ}
    (h : m+u ≡ 2*c [MOD 4]) (h' : m'+u' ≡ 2*c' [MOD 4])
    (hu : 2 ∣ u') (hc : 2 ∣ c') :
    m*m' + u*u' ≡ 2*(c*c') [MOD 4] := by
  have hm : m' ≡ u' [MOD 4] := by unfold Nat.ModEq at *; omega
  have ha := h.mul_right u'
  have hb := hm.mul_left m
  have hz : 4 ∣ 2*c*u' := by
    obtain ⟨v,rfl⟩ := hu
    exact ⟨c*v, by ring⟩
  have ht : 4 ∣ 2*(c*c') := by
    obtain ⟨v,rfl⟩ := hc
    exact ⟨c*v, by ring⟩
  rw [add_mul] at ha
  unfold Nat.ModEq at *
  omega

theorem four_law (n : ℕ) (hn : 0 < n) : FourLaw n (psi n) (nuTwo n) (cusp n) := by
  unfold psi nuTwo cusp
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp [assemble_one, FourLaw, Nat.ModEq]
  | prime_pow p e hp he =>
    rw [assemble_power _ hp he, assemble_power _ hp he, assemble_power _ hp he]
    rcases hp.eq_two_or_odd with rfl | ho
    · exact four_even he
    · exact four_odd ho
  | coprime a b ha hb h ia ib =>
    simp only [assemble_mul _ (by omega : a ≠ 0) (by omega : b ≠ 0) h]
    obtain ⟨h₁,ha'⟩ := ia (by omega)
    obtain ⟨h₂,hb'⟩ := ib (by omega)
    constructor
    · by_cases d : 2 ∣ b
      · obtain ⟨hu,hc⟩ := ha' ha (fun x => Nat.not_coprime_of_dvd_of_dvd (by decide) x d h)
        simpa only [mul_comm] using even_product h₂ h₁ hu hc
      · exact even_product h₁ h₂ (hb' hb d).1 (hb' hb d).2
    · intro _ d
      obtain ⟨hu,hc⟩ := ha' ha (fun x => d (dvd_mul_of_dvd_left x _))
      exact ⟨dvd_mul_of_dvd_left hu _, dvd_mul_of_dvd_left hc _⟩

theorem branch_integrality (n : ℕ) (hn : 0 < n) :
    (12 : ℤ) ∣ 12 + (psi n : ℤ) - 3 * nuTwo n - 4 * nuThree n - 6 * cusp n := by
  have hu := (four_law n hn).1
  have hv := order_three n hn
  unfold Nat.ModEq at hu hv
  omega

#print axioms order_three_local
#print axioms order_three
#print axioms four_odd
#print axioms four_even
#print axioms even_product
#print axioms four_law
#print axioms branch_integrality
end EffectiveModularCurvesAndIsogenies
