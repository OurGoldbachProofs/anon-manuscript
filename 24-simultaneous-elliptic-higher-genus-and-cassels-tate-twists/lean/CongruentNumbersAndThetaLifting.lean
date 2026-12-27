module
public import CongruentNumbersAndThetaLifting.ReflectedPlaces
public import CongruentNumbersAndThetaLifting.FermatAreas
public import CongruentNumbersAndThetaLifting.InfiniteTriangles
public import CongruentNumbersAndThetaLifting.ProductFamilies
public import CongruentNumbersAndThetaLifting.SupersingularFibres
public import CongruentNumbersAndThetaLifting.TernaryTable
public import CongruentNumbersAndThetaLifting.TorsionGroups
public import CongruentNumbersAndThetaLifting.ZagierCertificate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace CongruentNumbersAndThetaLifting

/-- The three small exclusions and the sharp failure of their residue-class
extrapolation are independent of the analytic hypotheses. -/
theorem small_areas_and_counterexamples :
    (¬Congruent 1 ∧ ¬Congruent 2 ∧ ¬Congruent 3) ∧
    (∀ r : ℕ, (r=1 ∨ r=2 ∨ r=3) → ∀ N : ℕ,
      ∃ n : ℕ, N < n ∧ Squarefree n ∧ n%8=r ∧ Congruent n) :=
  ⟨three_exclusions,fun _ => even_sign_unbounded⟩

#print axioms small_areas_and_counterexamples

end CongruentNumbersAndThetaLifting
