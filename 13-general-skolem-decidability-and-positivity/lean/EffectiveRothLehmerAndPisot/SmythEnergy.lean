module

public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveRothLehmerAndPisot

noncomputable section
open PowerSeries
open scoped ComplexConjugate


/-- Energy in a finite coefficient window. -/
def smEnergy (n : ℕ) (p : PowerSeries ℂ) : ℝ :=
  ∑ i ∈ Finset.range (n+1), Complex.normSq (coeff i p)

lemma smEnergy_const (n : ℕ) (a : ℂ) (p : PowerSeries ℂ) :
    smEnergy n (C a * p) = ‖a‖ ^ 2 * smEnergy n p := by
  simp [smEnergy, coeff_C_mul, Finset.mul_sum, Complex.sq_norm]

lemma smEnergy_linear (n : ℕ) (a : ℂ) (w : PowerSeries ℂ) :
    smEnergy n ((1 + C (conj a) * X) * w) - smEnergy n ((X + C a) * w) =
    (1 - ‖a‖ ^ 2) * Complex.normSq (coeff n w) := by
  rw [Complex.sq_norm]
  induction n with
  | zero =>
    simp [smEnergy, add_mul, mul_assoc, coeff_C_mul]
    ring
  | succ n ih =>
    have step (p : PowerSeries ℂ) : smEnergy (n+1) p =
        smEnergy n p + Complex.normSq (coeff (n+1) p) :=
      Finset.sum_range_succ _ _
    rw [step, step, add_sub_add_comm, ih]
    simp only [add_mul, one_mul, mul_assoc, map_add, coeff_C_mul, coeff_succ_X_mul,
      Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]
    ring

/-- A common outer polynomial majorises both orientations on every finite section. -/
def SmMajorant (p : Polynomial ℂ) : Prop :=
  ∃ d : PowerSeries ℂ, ‖constantCoeff d‖ = p.mahlerMeasure ∧
    ∀ (n : ℕ) (u : PowerSeries ℂ), smEnergy n ((p : PowerSeries ℂ) * u) ≤ smEnergy n (d * u) ∧
      smEnergy n (((p.reverse.map (starRingEnd ℂ)) : PowerSeries ℂ) * u) ≤ smEnergy n (d * u)

lemma smMajorant_const (a : ℂ) : SmMajorant (Polynomial.C a) := by
  refine ⟨C a, by simp [Polynomial.mahlerMeasure_const], ?_⟩
  intro n u
  simp [smEnergy_const]

lemma smMajorant_linear (a : ℂ) : SmMajorant (Polynomial.X + Polynomial.C a) := by
  have e : (Polynomial.X + Polynomial.C a).reverse = 1 + Polynomial.C a * Polynomial.X := by
    rw [Polynomial.reverse, Polynomial.natDegree_X_add_C, Polynomial.reflect_add,
      Polynomial.reflect_C, pow_one]
    have hx : Polynomial.reflect 1 (Polynomial.X : Polynomial ℂ) = 1 := by
      simp
    rw [hx]
  unfold SmMajorant
  rw [e, Polynomial.mahlerMeasure_X_add_C]
  simp only [Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C, Polynomial.map_add,
    Polynomial.map_one, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C, Polynomial.coe_one,
    Polynomial.coe_mul]
  rcases le_total ‖a‖ 1 with h | h
  · refine ⟨1 + C (conj a) * X, by simp [max_eq_left h], fun n u => ⟨?_, le_rfl⟩⟩
    rw [← sub_nonneg, smEnergy_linear]
    exact mul_nonneg (by nlinarith only [h, norm_nonneg a]) (Complex.normSq_nonneg _)
  · refine ⟨X + C a, by simp [max_eq_right h], fun n u => ⟨le_rfl, ?_⟩⟩
    rw [← sub_nonpos, smEnergy_linear]
    exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith only [h]) (Complex.normSq_nonneg _)

lemma smMajorant_mul {p q : Polynomial ℂ} (hp : SmMajorant p) (hq : SmMajorant q) :
    SmMajorant (p * q) := by
  obtain ⟨d, hd, h⟩ := hp
  obtain ⟨e, he, g⟩ := hq
  refine ⟨d * e, by rw [map_mul, norm_mul, hd, he, Polynomial.mahlerMeasure_mul], ?_⟩
  intro n u
  rw [Polynomial.reverse_mul_of_domain, Polynomial.map_mul, Polynomial.coe_mul, Polynomial.coe_mul,
    mul_assoc, mul_assoc, mul_assoc]
  constructor
  · refine (h n _).1.trans ?_
    rw [mul_left_comm d, mul_left_comm d]
    exact (g n _).1
  · refine (h n _).2.trans ?_
    rw [mul_left_comm d, mul_left_comm d]
    exact (g n _).2

theorem smMajorant_all (p : Polynomial ℂ) : SmMajorant p := by
  have h := IsAlgClosed.splits p
  induction h using Submonoid.closure_induction with
  | mem p h =>
    obtain (⟨r, rfl⟩ | ⟨a, rfl⟩) := h
    · exact smMajorant_const r
    · exact smMajorant_linear a
  | one => simpa using smMajorant_const 1
  | mul x y _ _ hx hy => exact smMajorant_mul hx hy

def SmBound (M : ℝ) (f : PowerSeries ℂ) : Prop :=
  ∀ (n : ℕ) (u : PowerSeries ℂ), smEnergy n (f * u) ≤ M ^ 2 * smEnergy n u

lemma smNormalise {d p : PowerSeries ℂ} {M : ℝ} (hd : ‖constantCoeff d‖ = M)
    (hd0 : constantCoeff d ≠ 0)
    (hp : ∀ (n : ℕ) (u : PowerSeries ℂ), smEnergy n (p * u) ≤ smEnergy n (d * u)) :
    SmBound M (p * (C (constantCoeff d) * d⁻¹)) := by
  intro n u
  rw [mul_assoc]
  refine (hp n _).trans ?_
  rw [← mul_assoc d, mul_left_comm d, PowerSeries.mul_inv_cancel d hd0, mul_one,
    smEnergy_const, hd]

lemma smBound_sign {M : ℝ} {f : PowerSeries ℂ} (h : SmBound M f) (s : ℂ) (hs : ‖s‖ = 1) :
    SmBound M (C s * f) := by
  intro n u
  rw [mul_assoc, smEnergy_const, hs, one_pow, one_mul]
  exact h n u

#print axioms smEnergy_const
#print axioms smEnergy_linear
#print axioms smMajorant_const
#print axioms smMajorant_linear
#print axioms smMajorant_mul
#print axioms smMajorant_all
#print axioms smNormalise
#print axioms smBound_sign

end
end EffectiveRothLehmerAndPisot
