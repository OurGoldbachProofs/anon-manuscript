module
public import LorentzianMatroidExpansion.SharpSupport
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LorentzianMatroidExpansion.Sharp

noncomputable section

/-- Degree-three derivative table. Only the pure third-coordinate cube vanishes. -/
def cubic : Table (Fin 3) := fun s => if s.count 2 < 3 then 6 else 0

theorem cubicExchange : MConvex 3 cubic := by
  apply boxExchange (fun i => if i = 2 then 2 else 3)
  intro s hs
  constructor
  · intro h i
    unfold cubic at h
    split at h
    · split
      · subst i
        omega
      · exact (Multiset.count_le_card i s).trans hs.le
    · exact False.elim (lt_irrefl _ h)
  · intro h
    have h₂ : s.count 2 ≤ 2 := by simpa using h 2
    norm_num [cubic, show s.count 2 < 3 by omega]

theorem cubicForm (i : Fin 3) (x : Vec (Fin 3)) :
    LorentzianMatroidExpansion.form (hess cubic {i}) x x =
      6 * (x 0 + x 1 + x 2)^2 - (if i = 2 then 6 * (x 2)^2 else 0) := by
  fin_cases i <;> norm_num [LorentzianMatroidExpansion.form, hess, cubic,
    Multiset.count_cons, Fin.sum_univ_succ] <;> ring

theorem cubicLorentzian : Lorentzian 3 cubic where
  nn s := by unfold cubic; split <;> norm_num
  exch := cubicExchange
  test s hs := by
    obtain ⟨i,rfl⟩ := Multiset.card_eq_one.mp (show s.card = 1 by omega)
    apply one_domination (hsymmetric _ _) (fun _ => 3)
    intro x
    rw [cubicForm]
    norm_num [Fin.sum_univ_succ]
    split <;> linarith only [sq_nonneg (x 0 + x 1 + x 2), sq_nonneg (x 2)]

/-- Polar evaluation, dividing by 3! since the indices range over ordered triples. -/
def evalThree {I : Type} [Fintype I] (p : Table I) (x : I → ℂ) : ℂ :=
  (∑ i, ∑ j, ∑ k, (p (i ::ₘ j ::ₘ {k}) : ℂ) * x i * x j * x k) / 6

def StableThree {I : Type} [Fintype I] (p : Table I) : Prop :=
  ∀ x : I → ℂ, (∀ i, 0 < (x i).im) → evalThree p x ≠ 0

set_option maxHeartbeats 1200000 in
theorem cubicValue (x : Fin 3 → ℂ) :
    evalThree cubic x = (x 0 + x 1 + x 2)^3 - (x 2)^3 := by
  norm_num [evalThree, cubic, Multiset.count_cons, Fin.sum_univ_succ]
  ring

def cubicLine (t : ℂ) (i : Fin 3) : ℂ := if i = 2 then t + 1 else t

theorem cubicRestriction (t : ℂ) :
    evalThree cubic (cubicLine t) = 2*t*(13*t^2 + 12*t + 3) := by
  rw [cubicValue]
  norm_num [cubicLine]
  ring

theorem cubicDiscriminant : (12:ℤ)^2 - 4 * 13 * 3 = -12 := by norm_num

def cubicRoot : ℂ := ⟨-6/13, Real.sqrt 3 / 13⟩

theorem upperRoot : 0 < cubicRoot.im := by
  change 0 < Real.sqrt 3 / 13
  positivity

theorem cubicRootEq : 13*cubicRoot^2 + 12*cubicRoot + 3 = 0 := by
  apply Complex.ext <;> norm_num [cubicRoot, pow_two] <;>
    linarith only [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

theorem cubicZero :
    (∀ i, 0 < (cubicLine cubicRoot i).im) ∧ evalThree cubic (cubicLine cubicRoot) = 0 := by
  constructor
  · intro i
    unfold cubicLine
    split <;> simpa using upperRoot
  · rw [cubicRestriction, cubicRootEq, mul_zero]

theorem lorentzianNotStable : Lorentzian 3 cubic ∧ ¬ StableThree cubic :=
  ⟨cubicLorentzian, fun h => h _ cubicZero.1 cubicZero.2⟩

end

end LorentzianMatroidExpansion.Sharp
