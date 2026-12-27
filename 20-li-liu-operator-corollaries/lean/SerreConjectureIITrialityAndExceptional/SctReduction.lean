import SerreConjectureIITrialityAndExceptional.SctMatrixCubic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000

namespace SerreConjectureIITrialityAndExceptional.Tits

variable {K : Type} [Field K]
variable {A : Type} [Ring A] [Algebra K A]
variable (C : Cubic K A)


theorem explicitReduction (t : K) (ht : t ≠ 0) (a : A) (ha : C.N a = t)
    (h0 : C.adj 0 = 0) [Nontrivial A] :
    let X : J A := (a,1,C.adj a)
    X ≠ 0 ∧ sharp C t X = 0 ∧ norm C t X = 0 := by
  have h : C.adj (C.adj a) = t • a := by simpa [h0,ha] using C.mixed 1 a 0
  have e : C.N 1 = 1 := by
    apply mul_left_cancel₀ ht
    rw [mul_one, ← ha, ← C.mult, mul_one]
  dsimp
  refine ⟨fun g => one_ne_zero (congrArg (fun X : J A => X.2.1) g),?_,?_⟩
  · simp [sharp, h, C.normal, C.mulL, ha, smul_smul, inv_mul_cancel₀ ht]
  · simp [norm, C.normAdj, C.mulR, C.degree, ha, e]
    field_simp
    ring

theorem splitReduction (t : K) (ht : t ≠ 0) :
    ∃ X : J (M K), X ≠ 0 ∧ sharp matrixCubic t X = 0 ∧ norm matrixCubic t X = 0 := by
  let a := Matrix.diagonal ![t,1,1]
  have ha : matrixCubic.N a = t := by
    change a.det = t
    simp [a, Matrix.det_diagonal, Fin.prod_univ_succ]
  exact ⟨_,explicitReduction matrixCubic t ht a ha (by
    change Matrix.adjugate (0 : M K) = 0
    simp)⟩

end SerreConjectureIITrialityAndExceptional.Tits
