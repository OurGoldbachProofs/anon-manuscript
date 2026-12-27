import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace AbelianArtinAllG.AnalyticInputs

/-- A normalized estimate for degree-one prime ideals of a field of
degree n, with the ramified primes omitted. -/
def PrimeIdealError (count : ℕ → ℝ) (li : ℝ → ℝ) (n : ℕ) (disc C : ℝ) : Prop :=
  ∀ X : ℕ, 2 ≤ X → |count X - li X| ≤
    C * Real.sqrt X * (Real.log (2*|disc|)+n*Real.log (2*X)) * Real.log (2*X)

/-- For a nondegenerate tuple, the image over torsion has bounded index. -/
def DivisionIndex (dim columns : ℕ) (imageOrder : ℕ → ℕ) : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ m : ℕ, 0 < m →
    m^(2*dim*columns) ≤ C * imageOrder m

def RootDiscriminant (degree : ℕ → ℕ) (disc : ℕ → ℤ) : Prop :=
  ∃ C : ℝ, ∀ᶠ q : ℕ in Filter.atTop, Nat.Prime q →
    Real.log |(disc q : ℝ)| ≤ degree q *
      ((1+1/((q:ℝ)-1))*Real.log q + C)

def EvaluationEstimate (g r : ℕ) (weight : ℕ → ℝ) (order : ℕ → ℕ) (K : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in Filter.atTop, ∀ P : Finset ℕ,
    (∑ p ∈ P, weight p * ∑ j ∈ Finset.range N,
      max 0 ((N:ℝ) - order p * ((j+g).choose g : ℝ))) ≤
      (K+ε)*(N:ℝ)^((1:ℝ)+1/g+2/r)

/-- Normalized moments on the selected central band. -/
def WindowBound (band : ℕ → ℕ → Finset ℕ) (w s : ℕ → ℝ) (a M : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in Filter.atTop,
    ∀ᶠ X : ℕ in Filter.atTop, (∑ p ∈ band H X, w p * s p^a) ≤ (M+ε)*H

def Discrepancy {τ : Type} (count : ℕ → (τ → ℝ) → ℝ)
    (law : (τ → ℝ) → ℝ) (li : ℕ → ℝ) (error : ℕ → ℝ) : Prop :=
  ∀ᶠ X : ℕ in Filter.atTop, ∀ f : τ → ℝ, (∀ t, |f t| ≤ 1) →
    |count X f - li X * law f| ≤ error X

def ExceptionMass {τ : Type} (count a : ℕ → (τ → ℝ) → ℝ) (loss : ℕ → ℝ) : Prop :=
  ∀ᶠ X : ℕ in Filter.atTop, ∀ f : τ → ℝ, (∀ t, |f t| ≤ 1) →
    |count X f-a X f| ≤ 2*loss X

theorem complete_law {τ : Type} (all small : ℕ → (τ → ℝ) → ℝ)
    (law : (τ → ℝ) → ℝ) (li error loss : ℕ → ℝ)
    (sieve : Discrepancy small law li error) (height : ExceptionMass all small loss) :
    Discrepancy all law li (fun X => error X + 2*loss X) := by
  unfold Discrepancy at sieve ⊢
  unfold ExceptionMass at height
  filter_upwards [sieve,height] with X hs ht
  intro f hf
  calc
    _ ≤ |all X f-small X f|+|small X f-li X*law f| := abs_sub_le _ _ _
    _ ≤ _ := by rw [add_comm]; exact add_le_add (hs f hf) (ht f hf)

theorem point_mass {τ : Type} [DecidableEq τ] (count : ℕ → (τ → ℝ) → ℝ)
    (law : (τ → ℝ) → ℝ) (li error : ℕ → ℝ)
    (estimate : Discrepancy count law li error) (t : τ) :
    ∀ᶠ X : ℕ in Filter.atTop,
      |count X (fun u => if u = t then 1 else 0) -
        li X * law (fun u => if u = t then 1 else 0)| ≤ error X := by
  unfold Discrepancy at estimate
  filter_upwards [estimate] with X h
  apply h
  intro u
  split <;> norm_num

theorem determinant_tail (g r N : ℕ) (P : Finset ℕ) (w : ℕ → ℝ) (order : ℕ → ℕ)
    (hp : ∀ p ∈ P, 0 ≤ w p) (hm : ∀ p ∈ P, 2*order p ≤ N) (hn : 0 < N)
    (C : ℝ) (h : (∑ p ∈ P, w p * ∑ j ∈ Finset.range N,
      max 0 ((N:ℝ) - order p * ((j+g).choose g : ℝ))) ≤
      C*(N:ℝ)^((1:ℝ)+1/g+2/r)) :
    (∑ p ∈ P, w p) * ((N:ℝ)/2) ≤ C*(N:ℝ)^((1:ℝ)+1/g+2/r) := by
  apply le_trans _ h
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum (fun p h' => mul_le_mul_of_nonneg_left ?_ (hp p h'))
  have e : 2*(order p:ℝ) ≤ N := by exact_mod_cast hm p h'
  refine le_trans ?_ (Finset.single_le_sum (f := fun j =>
    max 0 ((N:ℝ) - order p * ((j+g).choose g : ℝ)))
    (fun _ _ => le_max_left _ _) (Finset.mem_range.mpr hn))
  apply le_trans _ (le_max_right _ _)
  simp only [zero_add, Nat.choose_self, Nat.cast_one, mul_one]
  linarith

end AbelianArtinAllG.AnalyticInputs

#print axioms AbelianArtinAllG.AnalyticInputs.complete_law
#print axioms AbelianArtinAllG.AnalyticInputs.point_mass
#print axioms AbelianArtinAllG.AnalyticInputs.determinant_tail
