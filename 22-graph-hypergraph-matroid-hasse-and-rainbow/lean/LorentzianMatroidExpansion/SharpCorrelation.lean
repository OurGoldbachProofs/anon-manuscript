module
public import LorentzianMatroidExpansion.Inertia
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LorentzianMatroidExpansion.Sharp

noncomputable section

/-- The squarefree cubic has one monomial for each three-element set.
A set containing both 0 and 1 receives coefficient four. -/
def rayWeight (i j k : Fin 5) : ℕ :=
  if i = j ∨ i = k ∨ j = k then 0 else
  if (i = 0 ∨ j = 0 ∨ k = 0) ∧ (i = 1 ∨ j = 1 ∨ k = 1) then 4 else 1

theorem raySupport : ∀ i j k, 0 < rayWeight i j k ↔ i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  decide +kernel

theorem raySym : (∀ i j k, rayWeight i j k = rayWeight j i k) ∧
    (∀ i j k, rayWeight i j k = rayWeight i k j) := by
  decide +kernel

def rayLink (i : Fin 5) : Kernel (Fin 5) := fun j k => (rayWeight i j k : ℝ)

/-- Coordinates of a rank-one majorant. -/
def rayMajorant (i j : Fin 5) : ℝ :=
  if i = j then 0 else if j.val < 2 then (if i.val < 2 then 4 else 2) else 1

def sumSquares (a b c d : ℝ) : ℝ := (4*a)^2 + b^2 + c^2 + d^2

def pairSquares (a b c d : ℝ) : ℝ :=
  2*(a-b)^2 + 2*(a+b+(c+d)/2)^2 + (c-d)^2/2

def rayRemainder (i : Fin 5) (x : Vec (Fin 5)) : ℝ :=
  match i.val with
  | 0 => sumSquares (x 1) (x 2) (x 3) (x 4)
  | 1 => sumSquares (x 0) (x 2) (x 3) (x 4)
  | 2 => pairSquares (x 0) (x 1) (x 3) (x 4)
  | 3 => pairSquares (x 0) (x 1) (x 2) (x 4)
  | _ => pairSquares (x 0) (x 1) (x 2) (x 3)

set_option maxHeartbeats 2300000 in
theorem rayIdentity (i : Fin 5) (x : Vec (Fin 5)) :
    (∑ j, rayMajorant i j * x j)^2 -
      LorentzianMatroidExpansion.form (rayLink i) x x = rayRemainder i x := by
  fin_cases i <;>
    norm_num [LorentzianMatroidExpansion.form, rayLink, rayWeight, rayMajorant, rayRemainder,
      sumSquares, pairSquares, Fin.sum_univ_succ] <;> ring

theorem rayOnePos (i : Fin 5) : OnePos (rayLink i) := by
  apply one_domination _ (rayMajorant i)
  · intro x
    rw [← sub_nonneg, rayIdentity]
    unfold rayRemainder
    split <;> first | unfold sumSquares; positivity | unfold pairSquares; positivity
  · intro j k
    exact congrArg (fun w : ℕ => (w : ℝ)) (raySym.2 i j k)

/-- Count ordered triples, retaining all six permutations of each set. -/
def rayCount (event : Fin 5 → Fin 5 → Fin 5 → Bool) : ℕ :=
  ∑ i, ∑ j, ∑ k, if event i j k then rayWeight i j k else 0

def containsPoint (v i j k : Fin 5) : Bool := i == v || j == v || k == v

def rayProb (event : Fin 5 → Fin 5 → Fin 5 → Bool) : ℝ :=
  (rayCount event : ℝ) / rayCount (fun _ _ _ => true)

def both : Fin 5 → Fin 5 → Fin 5 → Bool :=
  fun i j k => containsPoint 0 i j k && containsPoint 1 i j k

theorem rayCounts : rayCount (fun _ _ _ => true) = 114 ∧
    rayCount (containsPoint 0) = 90 ∧ rayCount (containsPoint 1) = 90 ∧
    rayCount both = 72 := by
  decide +kernel

theorem rayCovariance :
    rayProb both - rayProb (containsPoint 0) * rayProb (containsPoint 1) = 3/361 := by
  obtain ⟨h, h₀, h₁, h₂⟩ := rayCounts
  norm_num [rayProb, h, h₀, h₁, h₂]

theorem positiveCorrelation : (∀ i, OnePos (rayLink i)) ∧
    rayProb (containsPoint 0) * rayProb (containsPoint 1) < rayProb both := by
  exact ⟨rayOnePos, by linarith only [rayCovariance]⟩

end

end LorentzianMatroidExpansion.Sharp
