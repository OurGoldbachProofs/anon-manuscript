import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveDiscriminantsAndMalle.KummerSieve

/-- The local density of squarefree product in an ordered pair. -/
noncomputable def pairDensity (t : ℝ) : ℝ := (1 - t) ^ 2 * (1 + 2 * t)

theorem densityEstimate {ι : Type} (s : Finset ι) (q : ι → ℝ)
    (hq : ∀ i ∈ s, 0 ≤ q i ∧ q i ≤ 1) :
    1 - 3 * (∑ i ∈ s, q i ^ 2) ≤ ∏ i ∈ s, pairDensity (q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨h₀, h₁⟩ := hq i (Finset.mem_insert_self i s)
    have hp : 0 ≤ pairDensity (q i) := by unfold pairDensity; positivity
    have hu : pairDensity (q i) ≤ 1 := by
      unfold pairDensity
      nlinarith only [mul_nonneg (sq_nonneg (q i)) (show 0 ≤ 3 - 2 * q i by linarith)]
    have hs : 0 ≤ ∑ j ∈ s, q j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hl : 1 - 3 * q i ^ 2 ≤ pairDensity (q i) := by
      unfold pairDensity
      nlinarith only [pow_nonneg h₀ 3]
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    calc
      _ ≤ pairDensity (q i) * (1 - 3 * ∑ j ∈ s, q j ^ 2) := by
        linarith only [hl, mul_nonneg (sub_nonneg.mpr hu) hs]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih fun j hj => hq j (Finset.mem_insert_of_mem hj)) hp

theorem localSieve {ι : Type} (s : Finset ι) (q : ι → ℝ)
    (hq : ∀ i ∈ s, 0 ≤ q i ∧ q i ≤ 1)
    (hs : ∑ i ∈ s, q i ^ 2 ≤ 1 / 16 + 1 / 625 + 2 / 10)
    (v count : ℕ)
    (crt : (count : ℝ) = v * ((2 / 3 : ℝ) ^ 2 * (6 / 7) ^ 4) *
      ∏ i ∈ s, pairDensity (q i)) : v ≤ 22 * count := by
  have h : (1 : ℝ) / 22 ≤ ((2 / 3 : ℝ) ^ 2 * (6 / 7) ^ 4) *
      ∏ i ∈ s, pairDensity (q i) := by
    linarith only [densityEstimate s q hq, hs]
  have hu : (v : ℝ) ≤ 22 * count := by
    rw [crt]
    linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) v)]
  exact_mod_cast hu

theorem packingConstant {u : ℝ} (hu : 1 / 2 ≤ u) :
    (1 + Real.sqrt 3 * u) ^ 2 ≤ 14 * u ^ 2 := by
  have hp : 0 ≤ u := by linarith
  have hr : Real.sqrt 3 ≤ 26 / 15 := Real.sqrt_le_iff.mpr (by norm_num)
  calc
    _ ≤ (2 * u + 26 / 15 * u) ^ 2 := by gcongr; linarith
    _ ≤ _ := by linarith only [sq_nonneg u]

theorem largeSieve {ι A : Type} [DecidableEq A] (s : Finset ι)
    (samples good : Finset A) (bad : ι → Finset A) (v : ℕ) (q : ι → ℝ)
    (cover : samples \ good ⊆ s.biUnion bad)
    (localBound : ∀ i ∈ s, ((bad i).card : ℝ) ≤
      (14 + 14 + 14 ^ 2) * v * q i ^ 2)
    (mass : ∑ i ∈ s, q i ^ 2 ≤ 2 / 16384) :
    16384 * samples.card ≤ 16384 * good.card + 448 * v := by
  have h₁ := (Finset.card_le_card cover).trans Finset.card_biUnion_le
  have h₂ : samples.card ≤ (∑ i ∈ s, (bad i).card) + good.card :=
    Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add_right h₁ _)
  have h₃ : (samples.card : ℝ) ≤ (∑ i ∈ s, ((bad i).card : ℝ)) + good.card := by
    exact_mod_cast h₂
  have h₄ := Finset.sum_le_sum localBound
  rw [← Finset.mul_sum] at h₄
  have h₅ := mul_le_mul_of_nonneg_left mass (Nat.cast_nonneg (α := ℝ) v)
  have h₆ : 16384 * (samples.card : ℝ) ≤ 16384 * good.card + 448 * v := by
    linarith only [h₃, h₄, h₅]
  exact_mod_cast h₆

theorem normBound {x y l : ℝ} (hx : l ≤ x) (hy : l ≤ y)
    (hx' : x ≤ 2 * l) (hy' : y ≤ 2 * l) :
    x ^ 2 - x * y + y ^ 2 ≤ 4 * l ^ 2 := by
  rcases le_total x y with h | h <;> nlinarith

theorem orderTrace {R : Type} [CommRing R] (a b : R) :
    Matrix.det !![(3 : R), 0, 0; 0, 0, 3 * a * b; 0, 3 * a * b, 0] =
      -27 * (a * b) ^ 2 := by
  rw [Matrix.det_fin_three]
  simp
  ring

theorem coefficientBox {A : Type} [Fintype A] (n : ℕ) (radius : Fin (n - 1) → ℕ)
    (encode : A → Fin n × ((j : Fin (n - 1)) → Fin (2 * radius j + 1)))
    (h : Function.Injective encode) :
    Fintype.card A ≤ n * ∏ j, (2 * radius j + 1) := by
  simpa only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin] using
    Fintype.card_le_of_injective encode h

/-- `r` is the fourth root of the cubic discriminant cutoff.
Widths include the variation of the discriminant within one scale cell. -/
theorem directionCell {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (hu : t ≤ 1)
    (hmin : 1 ≤ 2 * r * t ^ 3) :
    4 / t ^ 6 * (1 + 1458 * r * t ^ 5) * (1 + 1458 * r * t ^ 3) *
      (1 + 1458 * r * t) * (1 + 1458 * r / t) ≤
      4 * 1460 ^ 3 * (r ^ 3 / t ^ 3 + 1458 * r ^ 4 * t ^ 2) := by
  have h₃ : t ^ 3 ≤ t := by simpa using pow_le_pow_of_le_one ht.le hu (show 1 ≤ 3 by decide)
  have h₀ : t ≤ 1 / t := (le_div_iff₀ ht).mpr (by nlinarith)
  have h₂ : 1 + 1458 * r * t ^ 3 ≤ 1460 * r * t ^ 3 := by linarith only [hmin]
  have h₄ : 1 + 1458 * r * t ≤ 1460 * r * t := by
    linarith only [hmin, mul_le_mul_of_nonneg_left h₃ hr.le]
  have h₆ : 1 + 1458 * r / t ≤ 1460 * r / t := by
    rw [div_eq_mul_one_div (1458 * r), div_eq_mul_one_div (1460 * r)]
    linarith only [h₄, mul_le_mul_of_nonneg_left h₀ hr.le]
  calc
    _ ≤ 4 / t ^ 6 * (1 + 1458 * r * t ^ 5) * (1460 * r * t ^ 3) *
        (1460 * r * t) * (1460 * r / t) := by gcongr
    _ = _ := by field_simp

/-- The quadratic fields are indexed by `i`. The local factors are
bounded by counts of ordered pairs of Eisenstein ideals. -/
theorem rayUpper {ι : Type} (s : Finset ι) (x C N : ℝ) (hx : 1 ≤ x)
    (h pairs inv : ι → ℝ) (hh : ∀ i ∈ s, 0 ≤ h i)
    (ray : N ≤ ∑ i ∈ s, 81 * h i * pairs i)
    (majorant : ∀ i ∈ s, pairs i ≤ 9 * Real.sqrt x * (1 + Real.log x) * inv i)
    (classes : ∑ i ∈ s, h i * inv i ≤ 3 * C) :
    N ≤ 2187 * C * Real.sqrt x * (1 + Real.log x) := by
  have hlog := Real.log_nonneg hx
  calc
    _ ≤ _ := ray
    _ ≤ ∑ i ∈ s, 81 * h i * (9 * Real.sqrt x * (1 + Real.log x) * inv i) :=
      Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (majorant i hi) (mul_nonneg (by norm_num) (hh i hi))
    _ = (729 * Real.sqrt x * (1 + Real.log x)) * ∑ i ∈ s, h i * inv i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intros
      ring
    _ ≤ (729 * Real.sqrt x * (1 + Real.log x)) * (3 * C) :=
      mul_le_mul_of_nonneg_left classes (by positivity)
    _ = _ := by ring

end EffectiveDiscriminantsAndMalle.KummerSieve

#print axioms EffectiveDiscriminantsAndMalle.KummerSieve.densityEstimate
#print axioms EffectiveDiscriminantsAndMalle.KummerSieve.localSieve
#print axioms EffectiveDiscriminantsAndMalle.KummerSieve.packingConstant
#print axioms EffectiveDiscriminantsAndMalle.KummerSieve.largeSieve
#print axioms EffectiveDiscriminantsAndMalle.KummerSieve.normBound
#print axioms EffectiveDiscriminantsAndMalle.KummerSieve.orderTrace
#print axioms EffectiveDiscriminantsAndMalle.KummerSieve.coefficientBox
#print axioms EffectiveDiscriminantsAndMalle.KummerSieve.directionCell
#print axioms EffectiveDiscriminantsAndMalle.KummerSieve.rayUpper
#print axioms EffectiveDiscriminantsAndMalle.KummerSieve.pairDensity
