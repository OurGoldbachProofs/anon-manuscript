module

public import EffectiveMordellWeilBSD.Lattice

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveMordellWeilBSD

open MeasureTheory
open scoped ENNReal

/-- The ellipsoid in coordinates adapted to a flag of lattice vectors. -/
def ellipsoid {V : Type*} [AddCommGroup V] [Module ℝ V] {r : ℕ}
    (c : Fin r → V →ₗ[ℝ] ℝ) (μ : Fin r → ℝ) : Set V :=
  {x | ∑ i, (c i x)^2 * (μ i)⁻¹ < 1}

theorem convexEllipsoid {V : Type*} [AddCommGroup V] [Module ℝ V] {r : ℕ}
    {c : Fin r → V →ₗ[ℝ] ℝ} {μ : Fin r → ℝ}
    (hp : ∀ i, 0 < μ i) : Convex ℝ (ellipsoid c μ) := by
  intro x hx y hy a b ha hb hab
  unfold ellipsoid at *
  simp only [Set.mem_ofPred_eq] at *
  have hu : a*(∑ i, (c i x)^2*(μ i)⁻¹)+b*(∑ i, (c i y)^2*(μ i)⁻¹) < 1 := by
    rcases ha.eq_or_lt with h|h
    · rw [← h] at hab
      rw [← h,show b=1 by linarith,zero_mul,zero_add,one_mul]
      exact hy
    linarith only [hab,mul_lt_mul_of_pos_left hx h,mul_le_mul_of_nonneg_left hy.le hb]
  refine lt_of_le_of_lt ?_ hu
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [map_add, map_smul, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (hp i).le)
  have he : a*(c i x)^2+b*(c i y)^2-(a*c i x+b*c i y)^2 =
      a*b*(c i x-c i y)^2 := by
    rw [show b=1-a by linarith]
    ring
  apply sub_nonneg.mp
  rw [he]
  positivity

/-- The first convex body theorem is applied to the compressed ellipsoid.
The lattice need not have a basis attaining the minima. -/
theorem ellipsoidVolume {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    {ν : Measure V} [Measure.IsAddHaarMeasure ν] {L : AddSubgroup V} [Countable L]
    {F : Set V} (fund : IsAddFundamentalDomain L F ν) {r : ℕ}
    {c : Fin r → V →ₗ[ℝ] ℝ} {μ : Fin r → ℝ}
    (f : Flag (fun x : {x : L // x ≠ 0} => fun i => (c i x.val)^2) μ) :
    ν (ellipsoid c μ) ≤ ν F * 2 ^ Module.finrank ℝ V := by
  by_contra! h
  have symm : ∀ x ∈ ellipsoid c μ, -x ∈ ellipsoid c μ := by
    intro x hx
    simpa [ellipsoid] using hx
  obtain ⟨x,hx,hm⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    fund symm (convexEllipsoid f.positive) h
  exact (not_lt_of_ge (compressFlag f ⟨x,hx⟩)) hm

/-- In orthonormal coordinates the squared volume of the ellipsoid
is the squared ball volume times the product of the squared minima. -/
theorem geometricSecond {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    {ν : Measure V} [Measure.IsAddHaarMeasure ν] {L : AddSubgroup V} [Countable L]
    {F : Set V} (fund : IsAddFundamentalDomain L F ν) {r : ℕ}
    (dim : Module.finrank ℝ V = r) (hf : ν F ≠ ⊤)
    {c : Fin r → V →ₗ[ℝ] ℝ} {μ : Fin r → ℝ} {v : ℝ}
    (f : Flag (fun x : {x : L // x ≠ 0} => fun i => (c i x.val)^2) μ)
    (jac : (ν (ellipsoid c μ)).toReal ^ 2 = v^2 * ∏ i, μ i) :
    v^2 * (∏ i, μ i) ≤ (2:ℝ)^(2*r) * (ν F).toReal^2 := by
  have h := ellipsoidVolume fund f
  rw [dim] at h
  have hv := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat] at hv
  rw [← jac, mul_comm 2 r, pow_mul, mul_comm, ← mul_pow]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg hv _

#print axioms convexEllipsoid
#print axioms ellipsoidVolume
#print axioms geometricSecond

end EffectiveMordellWeilBSD
