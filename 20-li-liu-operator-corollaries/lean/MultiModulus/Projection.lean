import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MultiModulus

/-- Unnormalised odd projector at one kernel element. No formal division by
    the size of a possibly empty fibre. -/
theorem oddOrthogonality {m : ℕ} [NeZero m] {u : ZMod m} (hu : IsUnit u) (v : ZMod m) :
    ∑ χ : DirichletCharacter ℂ m, (1 - χ (-1)) * (χ u⁻¹ * χ v) =
    (if u = v then (m.totient : ℂ) else 0) -
    (if u = -v then (m.totient : ℂ) else 0) := by
  rw [← DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu,
      ← DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro χ _
  have eq : χ (-v) = χ (-1) * χ v := by rw [← map_mul, neg_one_mul]
  rw [eq]
  ring

/-- Kernel Fourier inversion, summed over the full character group. -/
theorem kernelProject {m : ℕ} [NeZero m] (K : Finset (ZMod m))
    (h : ∀ u ∈ K, IsUnit u) (f : ZMod m → ℂ) (v : ZMod m) :
    (∑ χ : DirichletCharacter ℂ m,
      (∑ u ∈ K, f u * χ u⁻¹) * (1 - χ (-1)) * χ v) =
      (if v ∈ K then f v * (m.totient : ℂ) else 0) -
      (if -v ∈ K then f (-v) * (m.totient : ℂ) else 0) := by
  calc
    _ = ∑ u ∈ K, f u * ∑ χ : DirichletCharacter ℂ m, (1 - χ (-1)) * (χ u⁻¹ * χ v) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun χ _ => ?_
      ring
    _ = ∑ u ∈ K, f u *
        ((if u = v then (m.totient : ℂ) else 0) -
         (if u = -v then (m.totient : ℂ) else 0)) := by
      exact Finset.sum_congr rfl fun u hu => congrArg (f u * ·) (oddOrthogonality (h u hu) v)
    _ = _ := by
      simp [mul_sub, mul_ite, Finset.sum_sub_distrib]

/-- The difference of two arithmetic diagonals on any finite cutoff. -/
theorem diagonalDeletion (I : Finset ℕ) (a : ℕ → ℂ) (N k : ℕ) :
    (∑ i ∈ I, if i.Coprime (k * N) then a i else 0) =
    (∑ i ∈ I, if i.Coprime N then a i else 0) -
    ∑ i ∈ I, if i.Coprime N ∧ ¬i.Coprime k then a i else 0 := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [Nat.coprime_mul_iff_right]
  split_ifs <;> grind

/-- All doubling pairs delete identical diagonal subsets when N is even. -/
theorem pairedFilter (N : ℕ) (he : 2 ∣ N) (k i : ℕ) :
    i.Coprime (2 * k * N) ↔ i.Coprime (k * N) := by
  simp only [Nat.coprime_mul_iff_right]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.of_dvd_right he, h.1⟩, h.2⟩⟩

theorem centralPreserved {ι : Type} [DecidableEq ι] (I : Finset ι)
    (u : ι) (hu : u ∈ I) (c A : ι → ℂ) (hc : c u = 1)
    (h : ∀ i ∈ I, i ≠ u → A i = 0) : ∑ i ∈ I, c i * A i = A u := by
  rw [Finset.sum_eq_single_of_mem u hu]
  · rw [hc, one_mul]
  · intro i hi hne
    rw [h i hi hne, mul_zero]

/-- Difference of the larger odd family's nonlift mean and the lift mean. -/
theorem conductorShift (h lifted other full : ℚ) (hh : 1 < h)
    (mix : lifted + (h - 1) * other = h * full) :
    other - lifted = h / (h - 1) * (full - lifted) := by
  have hn : h - 1 ≠ 0 := by linarith
  field_simp
  linarith

/-- Convert the odd conductor cumulative probabilities to a mean exponent. -/
theorem conductorCDF {ι : Type} [Fintype ι] (v : ι → ℕ) (e : ℕ) (hv : ∀ i, v i ≤ e) :
    (∑ i, v i) + (∑ j ∈ Finset.range e, (Finset.univ.filter fun i => v i ≤ j).card) =
      Fintype.card ι * e := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm (s := Finset.range e), ← Finset.sum_add_distrib]
  calc
    _ = ∑ _ : ι, e := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [← Finset.card_filter]
      have hr : (Finset.range e).filter (fun j => v i ≤ j) = Finset.Ico (v i) e := by
        ext j
        simp [and_comm]
      rw [hr, Nat.card_Ico]
      exact Nat.add_sub_of_le (hv i)
    _ = _ := by simp

/-- At the two boundary lines the original Hardy weight ratio is at most 2. -/
theorem restrictionEnvelope (a c b t : ℝ) (hc : c ≤ a) (ha : a ≤ b) :
    Real.exp (2*a*t) + Real.exp (2*b*t) ≤
    2*(Real.exp (2*c*t) + Real.exp (2*b*t)) := by
  rcases le_total t 0 with ht | ht
  · have e : Real.exp (2*a*t) ≤ Real.exp (2*c*t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right (by linarith) ht)
    linarith [Real.exp_pos (2*c*t), Real.exp_pos (2*b*t)]
  · have e : Real.exp (2*a*t) ≤ Real.exp (2*b*t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) ht)
    linarith [Real.exp_pos (2*c*t)]

theorem differenceMultiplier (B : ℂ) (r : ℕ) (K : ℂ) :
    (∑ j ∈ Finset.range (r+1), (-B)^j * (r.choose j : ℂ) * K) = (1-B)^r*K := by
  rw [← Finset.sum_mul, sub_eq_neg_add, add_pow]
  simp

/-- Schur on the diffuse part, and the Euclidean cost of one column. -/
theorem oneColumn {ι : Type} (s : Finset ι) (a x : ι → ℝ) (C : ℝ)
    (hx : ∑ i ∈ s, x i ^ 2 ≤ 1) (ha : ∑ i ∈ s, a i ^ 2 ≤ C) :
    (∑ i ∈ s, a i * x i)^2 ≤ C := by
  calc
    _ ≤ (∑ i ∈ s, a i ^ 2) * ∑ i ∈ s, x i ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq s a x
    _ ≤ _ := (mul_le_of_le_one_right (Finset.sum_nonneg fun i _ => sq_nonneg (a i)) hx).trans ha

end MultiModulus
#print axioms MultiModulus.oddOrthogonality
#print axioms MultiModulus.kernelProject
#print axioms MultiModulus.diagonalDeletion
#print axioms MultiModulus.pairedFilter
#print axioms MultiModulus.centralPreserved
#print axioms MultiModulus.conductorShift
#print axioms MultiModulus.conductorCDF
#print axioms MultiModulus.restrictionEnvelope
#print axioms MultiModulus.differenceMultiplier
#print axioms MultiModulus.oneColumn
