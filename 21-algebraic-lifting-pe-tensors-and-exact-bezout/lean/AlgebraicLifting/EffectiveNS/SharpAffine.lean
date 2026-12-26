import AlgebraicLifting.EffectiveNS.AffineCertificate

/-! The pair of degrees `(r,1)` has critical degree `r`. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.EffectiveNS

open MvPolynomial Macaulay Finset

variable {K : Type} [Field K] {r : ℕ}

theorem linear_multiplier_lower_bound {a b : Form 1 K}
    (he : a * X 0 ^ r + b * (1 - X 0) = 1) :
    r ≤ b.totalDegree + 1 := by
  have hne : a ≠ 0 := by
    intro ha
    have h := congrArg (eval (fun _ : Fin 1 => (1 : K))) he
    simp [ha] at h
  have hr : r ≤ (a * X 0 ^ r).totalDegree := by
    rw [totalDegree_mul_of_isDomain hne (pow_ne_zero _ (X_ne_zero _)),totalDegree_X_pow]
    exact Nat.le_add_left _ _
  rw [eq_sub_of_add_eq he] at hr
  apply hr.trans
  apply (totalDegree_sub _ _).trans
  rw [totalDegree_one]
  apply max_le (Nat.zero_le _)
  apply (totalDegree_mul _ _).trans
  apply Nat.add_le_add_left
  exact (totalDegree_sub _ _).trans (by simp)

/-- With two equations in one variable all hypotheses of the affine
certificate hold, and decreasing the bound by one fails. -/
theorem affine_sharp (K : Type) [Field K] [IsAlgClosed K] (hr : 2 ≤ r) :
    (∃ a b : Form 1 K, a.totalDegree = 0 ∧ b.totalDegree = r - 1 ∧
      a * X 0 ^ r + b * (1 - X 0) = 1) ∧
    ¬ ∃ a b : Form 1 K, b.totalDegree ≤ (r - 1) - 1 ∧
      a * X 0 ^ r + b * (1 - X 0) = 1 := by
  let d : Fin 2 → ℕ := ![r,1]
  let f : Fin 2 → Form 1 K := ![X 0 ^ r,1 - X 0]
  have hd (i) : 0 < d i := by fin_cases i <;> simp [d]; omega
  have hf (i) : (f i).totalDegree ≤ d i := by
    fin_cases i
    · simp [d,f]
    exact (totalDegree_sub _ _).trans (by simp [d])
  have hz (y : Fin 1 → K) (hy : y ≠ 0) :
      ∃ i, eval y (homogeneousComponent (d i) (f i)) ≠ 0 := by
    refine ⟨0,?_⟩
    have hn : y 0 ≠ 0 := fun he => hy (funext fun i => (congrArg y (Subsingleton.elim i 0)).trans he)
    change eval y (homogeneousComponent r (X 0 ^ r)) ≠ 0
    rw [homogeneousComponent_eq_self (isHomogeneous_X_pow _ _),map_pow,eval_X]
    exact pow_ne_zero _ hn
  have ha (y : Fin 1 → K) : ∃ i, eval y (f i) ≠ 0 := by
    by_cases hy : y 0 = 0
    · exact ⟨1,by simp [f,hy]⟩
    exact ⟨0,by simpa [f] using pow_ne_zero r hy⟩
  have hD : 1 + ∑ j, (d j - 1) = r := by
    simp [Fin.sum_univ_two,d]
    omega
  obtain ⟨g,hg,he⟩ := affine_certificate (by simp) hd hf hz ha
  rw [Fin.sum_univ_two] at he
  change g 0 * X 0 ^ r + g 1 * (1 - X 0) = 1 at he
  constructor
  · have h₀ := hg 0
    have h₁ := hg 1
    rw [hD,show d 0 = r from rfl] at h₀
    rw [hD,show d 1 = 1 from rfl] at h₁
    have h := linear_multiplier_lower_bound he
    exact ⟨g 0,g 1,by omega,by omega,he⟩
  rintro ⟨a,b,hb,h⟩
  have := linear_multiplier_lower_bound h
  omega

end AlgebraicLifting.EffectiveNS
