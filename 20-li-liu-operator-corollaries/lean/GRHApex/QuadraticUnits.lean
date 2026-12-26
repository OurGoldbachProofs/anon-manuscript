module

public import GRHApex.ImaginaryQuadratic

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApex
noncomputable section
open NumberField NumberField.Units GRHPillars GRHDeep Real

namespace IQ

variable (K : Type*) [Field K] [NumberField K] {d : ℕ}

/-- A completed square computes four times the field norm. -/
theorem four_norm (B : Module.Basis (Fin 2) ℤ (𝓞 K)) (hB : B 0 = 1)
    (y : 𝓞 K) :
    4 * Algebra.norm ℤ y = (2 * B.repr y 0 + linearTerm K B * B.repr y 1)^2 -
      discr K * (B.repr y 1)^2 := by
  let u := B.repr y 0
  let v := B.repr y 1
  have hmul : y * B 1 = affine K B (v * constantTerm K B) (u + v * linearTerm K B) := by
    have ht : affine K B 0 1 = B 1 := by simp [affine]
    calc
      _ = affine K B u v * affine K B 0 1 := by rw [ht,affine_decomp K B y]
      _ = _ := by rw [affine_mul K B hB]; simp
  have hrepr (m n : ℤ) :
      B.repr (affine K B m n) 0 = m ∧ B.repr (affine K B m n) 1 = n := by
    simp only [affine,map_add,map_smul,Finsupp.add_apply,Finsupp.smul_apply]
    simp
  rw [Algebra.norm_eq_matrix_det B,Matrix.det_fin_two,discriminant K B hB]
  simp only [Algebra.leftMulMatrix_eq_repr_mul,hB,mul_one,hmul,(hrepr _ _).1,(hrepr _ _).2]
  unfold u v
  ring

theorem unit_sign (h : Module.finrank ℚ K = 2) (hd : discr K = -(d:ℤ))
    (h4 : 4 < d) (y : (𝓞 K)ˣ) : y = 1 ∨ y = -1 := by
  obtain ⟨B,hB⟩ := basis_exists K h
  have hf := four_norm K B hB (y:𝓞 K)
  have hu : Algebra.norm ℤ (y:𝓞 K) ≤ 1 := by
    rcases Int.isUnit_eq_one_or (y.isUnit.map (Algebra.norm ℤ)) with h|h <;> omega
  rw [hd,neg_mul,sub_neg_eq_add] at hf
  have hv : B.repr (y:𝓞 K) 1 = 0 := by
    by_contra hn
    have hl : (1:ℤ) ≤ (B.repr (y:𝓞 K) 1)^2 := by
      exact Int.add_one_le_of_lt (sq_pos_of_ne_zero hn)
    have hi := le_mul_of_one_le_right (Int.natCast_nonneg d) hl
    have hs := sq_nonneg (2 * B.repr (y:𝓞 K) 0 + linearTerm K B * B.repr (y:𝓞 K) 1)
    omega
  have he := presentation K B hB (y:𝓞 K)
  rw [hv,Int.cast_zero,zero_mul,add_zero] at he
  rw [hv,mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at hf
  let u := B.repr (y:𝓞 K) 0
  have hm : IsUnit u := by
    have h2 : Algebra.norm ℤ (y:𝓞 K) = u*u := by unfold u; linarith
    have hum := y.isUnit.map (Algebra.norm ℤ)
    rw [h2] at hum
    exact isUnit_of_mul_isUnit_left hum
  change (u:𝓞 K) = _ at he
  rcases Int.isUnit_eq_one_or hm with hx|hx
  · exact .inl (Units.ext (by rw [← he,hx]; simp))
  · exact .inr (Units.ext (by rw [← he,hx]; simp))

theorem torsion_two (h : Module.finrank ℚ K = 2) (hd : discr K = -(d:ℤ))
    (h4 : 4 < d) : torsionOrder K = 2 := by
  classical
  let f := fun x : torsion K => decide ((x:(𝓞 K)ˣ) = 1)
  have hi : Function.Injective f := by
    intro x y he
    have e : (x:(𝓞 K)ˣ) = 1 ↔ (y:(𝓞 K)ˣ) = 1 := by
      simpa [f] using he
    apply Subtype.ext
    rcases unit_sign K h hd h4 x with hx|hx
    · exact hx.trans (e.mp hx).symm
    · rcases unit_sign K h hd h4 y with hy|hy
      · exact (e.mpr hy).trans hy.symm
      · exact hx.trans hy.symm
  exact le_antisymm (by simpa [torsionOrder] using Nat.card_le_card_of_injective f hi)
    (torsion_bounds K h).1

theorem small_class_number [IsTotallyComplex K] (h : Module.finrank ℚ K = 2)
    (hd : discr K = -(d:ℤ)) (h4 : d ≤ 4) : classNumber K = 1 := by
  apply classNumber_eq_one_iff.mpr
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt
  rw [hd,abs_neg,abs_of_nonneg (Int.natCast_nonneg d),one_complex K h,h]
  norm_num [Nat.factorial]
  have h4' : (d:ℝ) ≤ 4 := by exact_mod_cast h4
  nlinarith only [h4',Real.pi_gt_three]

end IQ

variable (K : Type*) [Field K] [NumberField K] [IsTotallyComplex K] {d : ℕ}

/-- For discriminants below −4 the unit factor cancels exactly.
Both the character and its factorization are produced by the proof. -/
theorem class_number_formula [NeZero d] (h : Module.finrank ℚ K = 2) (hd : discr K = -(d:ℤ))
    (h4 : 4 < d) :
    ∃ χ : DirichletCharacter ℂ d, χ ≠ 1 ∧
      (∀ p : ℕ, p.Prime → χ p = (primeSymbol (-(d:ℤ)) p : ℂ)) ∧
      (∀ s : ℂ, 1 < s.re → dedekindZeta K s = riemannZeta s * χ.LFunction s) ∧
      (classNumber K : ℝ) = √(d:ℝ) / π * (χ.LFunction 1).re := by
  obtain ⟨χ,hχ,he,hf,hr⟩ := imaginary_quadratic_zeta K h hd
  refine ⟨χ,hχ,he,hf,?_⟩
  rw [IQ.formula K h hd χ hχ hf,IQ.torsion_two K h hd h4,hr,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (dedekindZeta_residue_pos K),Complex.ofReal_re]
  norm_num

/-- Uniform symmetric bounds with constant 400. The two exceptional
discriminants are covered by Minkowski's bound. -/
theorem class_number_two_sided (hg : PrimitiveGRH) (h : Module.finrank ℚ K = 2)
    (hd : discr K = -(d:ℤ)) :
    √(d:ℝ) / (400 * π * log (log (3 * (d:ℝ)))) ≤ (classNumber K : ℝ) ∧
    (classNumber K : ℝ) ≤ (400 / π) * √(d:ℝ) * log (log (3 * (d:ℝ))) := by
  refine ⟨(class_number_bounds hg K h hd).1,?_⟩
  obtain ⟨h2,hm⟩ := IQ.discr_size K h hd
  have h3 : 3 ≤ d := by omega
  have : NeZero d := ⟨by omega⟩
  by_cases h4 : 4 < d
  · obtain ⟨χ,hχ,_,_,he⟩ := class_number_formula K h hd h4
    have hl := GRHDeepExt.littlewood_explicit χ hg h2 hχ
    rw [he]
    calc
      _ ≤ √(d:ℝ) / π * (400 * log (log (3 * (d:ℝ)))) :=
        mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans hl.2) (by positivity)
      _ = _ := by ring
  · rw [IQ.small_class_number K h hd (le_of_not_gt h4),Nat.cast_one]
    have hs : 1 ≤ √(d:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast NeZero.pos d)
    have hl := (GRHDeepExt.Ihara.log_lower h3).2
    have hp : (100:ℝ) ≤ 400 / π := (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_le_four])
    calc
      _ ≤ (100 : ℝ) * 1 * (3/4) := by norm_num
      _ ≤ _ := by gcongr

theorem class_number_intrinsic (hg : PrimitiveGRH) (h : Module.finrank ℚ K = 2) :
    let d := ((discr K).natAbs : ℝ)
    √d / (400 * π * log (log (3 * d))) ≤ (classNumber K : ℝ) ∧
      (classNumber K : ℝ) ≤ (400 / π) * √d * log (log (3 * d)) :=
  class_number_two_sided K hg h (IQ.negative_discr K h)

end
end GRHApex
