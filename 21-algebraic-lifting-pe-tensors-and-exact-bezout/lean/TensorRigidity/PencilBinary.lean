import TensorRigidity.MinorPhi

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace TensorRigidity.Pencil
open Matrix LinearMap Module

open MvPolynomial TensorRigidity.Minor
variable {K β : Type*} [Field K]

/-- A short Hankel recurrence has an exponential solution. The degenerate
case has the solution r itself. No restriction on the characteristic. -/
theorem moment_root [IsAlgClosed K] (r s t : K) :
    ∃ x : K, ∀ a b c : K, a + b*r + c*s = 0 → a*r + b*s + c*t = 0 →
      a + b*x + c*x^2 = 0 := by
  by_cases h : s = r^2
  · subst s
    exact ⟨r, fun _ _ _ ha _ => ha⟩
  have hD := sub_ne_zero.mpr h
  let P : Polynomial K :=
    Polynomial.C (s-r^2) * Polynomial.X^2 + Polynomial.C (r*s-t) * Polynomial.X +
      Polynomial.C ((t-r*s)*r - (s-r^2)*s)
  have hP : P.degree ≠ 0 := by
    rw [show P.degree = 2 from Polynomial.degree_quadratic hD]
    norm_num
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root P hP
  rw [Polynomial.IsRoot.def] at hx
  simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C] at hx
  refine ⟨x, ?_⟩
  intro a b c ha hb
  apply (mul_eq_zero.mp (show (s-r^2) * (a + b*x + c*x^2) = 0 from ?_)).resolve_left hD
  linear_combination (s-r^2-(x-r)*r) * ha + (x-r) * hb + c * hx

theorem quad_two (M : Matrix (Fin 2) (Fin 2) K) :
    quad M = C (M 0 0) * X 0 ^ 2 + C (M 0 1 + M 1 0) * (X 0 * X 1) +
      C (M 1 1) * X 1 ^ 2 := by
  simp only [quad, Fin.sum_univ_two, map_add]
  ring

theorem moments (I : Ideal (MvPolynomial (Fin 2) K))
    (hne : X 0 ^ 3 ∉ I) :
    ∃ r s t : K, ∀ M : Matrix (Fin 2) (Fin 2) K, quad M ∈ I →
      M 0 0 + (M 0 1 + M 1 0)*r + M 1 1*s = 0 ∧
      M 0 0*r + (M 0 1 + M 1 0)*s + M 1 1*t = 0 := by
  let D := Ideal.Quotient.mkₐ K I
  have hv : D (X 0 ^ 3) ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hne
  obtain ⟨φ, hφ⟩ := Projective.exists_dual_eq_one K hv
  let f := φ.comp D.toLinearMap
  have hf : f (X 0 ^ 3) = 1 := hφ
  have hz (x : MvPolynomial (Fin 2) K) (hx : x ∈ I) : f x = 0 := by
    change φ (D x) = 0
    rw [show D x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  refine ⟨f (X 0 ^ 2 * X 1), f (X 0 * X 1 ^ 2), f (X 1 ^ 3), ?_⟩
  intro M hM
  have ha := hz _ (I.mul_mem_right (X 0) hM)
  have hb := hz _ (I.mul_mem_right (X 1) hM)
  rw [show quad M * X 0 =
    M 0 0 • (X 0 ^ 3 : MvPolynomial (Fin 2) K) +
    (M 0 1 + M 1 0) • (X 0 ^ 2 * X 1) +
    M 1 1 • (X 0 * X 1 ^ 2) by
      rw [quad_two]
      simp only [smul_eq_C_mul]
      ring] at ha
  rw [show quad M * X 1 =
    M 0 0 • (X 0 ^ 2 * X 1 : MvPolynomial (Fin 2) K) +
    (M 0 1 + M 1 0) • (X 0 * X 1 ^ 2) +
    M 1 1 • (X 1 ^ 3) by
      rw [quad_two]
      simp only [smul_eq_C_mul]
      ring] at hb
  simp only [map_add, map_smul, hf, smul_eq_mul, mul_one] at ha hb
  exact ⟨ha, hb⟩

/-- Any power certificate from binary quadrics can be replaced by a cubic
certificate, over the original field, even in characteristic two. -/
theorem binary_cubic (B : β → Matrix (Fin 2) (Fin 2) K) {m : ℕ}
    (h : X 0 ^ m ∈ Ideal.span (Set.range (quad ∘ B))) :
    X 0 ^ 3 ∈ Ideal.span (Set.range (quad ∘ B)) := by
  by_contra hne
  obtain ⟨r,s,t,hst⟩ := moments _ hne
  let g := algebraMap K (AlgebraicClosure K)
  obtain ⟨x, hx⟩ := moment_root (g r) (g s) (g t)
  let e := eval₂Hom g ![1,x]
  have hk : Ideal.span (Set.range (quad ∘ B)) ≤ RingHom.ker e := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply RingHom.mem_ker.mpr
    change e (quad (B i)) = 0
    obtain ⟨h1, h2⟩ := hst (B i) (Ideal.subset_span ⟨i, rfl⟩)
    have hs := hx (g (B i 0 0)) (g (B i 0 1 + B i 1 0)) (g (B i 1 1))
      (by simpa only [map_add, map_mul, map_zero] using congrArg g h1)
      (by simpa only [map_add, map_mul, map_zero] using congrArg g h2)
    rw [quad_two]
    simpa only [e, map_add, map_mul, eval₂Hom_X', eval₂Hom_C, map_pow, cons_val_zero,
      cons_val_one, one_pow, one_mul, mul_one] using hs
  have H : e (X 0 ^ m) = 0 := RingHom.mem_ker.mp (hk h)
  simp [e] at H

end TensorRigidity.Pencil
