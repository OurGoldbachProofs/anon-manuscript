module
public import HybridProjection

@[expose] public section
namespace PrimeWindowRefinement

/-- The plateau reaches the right endpoint. -/
theorem capped_intersection {w T : ℝ}
    (mixed : 4 ≤ 43*T+22*w) (second : 8/5 ≤ 31*T-82*w/3) :
    542/6965 ≤ T := by linarith

theorem plateau_attains :
    let w := (207:ℝ)/6965
    let T := (542:ℝ)/6965
    43*T+22*w = 4 ∧ 31*T-82*w/3 = 8/5 ∧
    T-w = 67/1393 ∧ w/3 = 69/6965 := by
  dsimp
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem end_limit :
    (13:ℝ)/20-271/6965 = 3405/5572 ∧
    (4135:ℝ)/6764-3405/5572 = 550/2355563 ∧
    (3:ℝ)/5-2/45 = 5/9 := by
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem improvement {η : ℝ} (hh : 1143/27860 < η) :
    (676-440*η)/8455 < 542/6965 := by linarith

theorem relation_slack {η : ℝ} (h : η ≤ 1/20) :
    let w := (207:ℝ)/6965
    let u := (67:ℝ)/1393
    let g := 4/5-w
    let a := 2/5+w/3
    let E := 2/5+2*η-2*u
    E-g-a+4*(4*u) < 0 := by
  dsimp
  linarith

theorem common_left :
    let g := (34:ℝ)
    let a := (18:ℝ)
    let H := (8:ℝ)
    let z := (68:ℝ)
    let E := (14:ℝ)
    2*H+4*z-4*45-4*a = 36 ∧
    E-g-a+4*H < 0 ∧ 50-E = 36 ∧ 58+32+2*50-E = z+58+50 := by
  dsimp
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem weighted_certificate {ι : Type} (s : Finset ι) (a w : ι → ℝ) {d : ℝ}
    (coeff : ∀ j ∈ s, 0 ≤ w j)
    (hyp : ∀ j ∈ s, 0 ≤ a j)
    (identity : d + ∑ j ∈ s, w j*a j = 0) : d ≤ 0 := by
  have h : 0 ≤ ∑ j ∈ s, w j*a j := Finset.sum_nonneg fun j hj =>
    mul_nonneg (coeff j hj) (hyp j hj)
  linarith

theorem transfer {b j β C C' : ℝ} (hj : 0 ≤ j)
    (base : b ≤ β-3*j+C') (budget : C' ≤ C) : b+j ≤ β+C := by linarith

#print axioms capped_intersection
#print axioms plateau_attains
#print axioms end_limit
#print axioms improvement
#print axioms relation_slack
#print axioms common_left
#print axioms weighted_certificate
#print axioms transfer

end PrimeWindowRefinement
