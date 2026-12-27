import Mathlib
import EffectiveDiscriminantsAndMalle.KummerCount
import EffectiveDiscriminantsAndMalle.PrimeCycles
import EffectiveDiscriminantsAndMalle.PermutationOrbits

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveDiscriminantsAndMalle.SexticGrowth

/-- The four bits denote membership of (0,0),(0,1),(1,0),(1,1) in the
joint image of the two quadratic characters. These are the identity,
surjectivity and addition conditions on the image. -/
def subdirect (a b c d : Bool) : Bool :=
  a && (c || d) && (b || d) &&
    (!(b && c) || d) && (!(b && d) || c) && (!(c && d) || b)

def allowed (x y : Bool) : List ℕ :=
  (if x then [1] else []) ++ (if y then [2] else [])

def fibre (a b c d : Bool) (g : ℕ) : List ℕ :=
  if PermutationOrbits.act g 0 < 3 then allowed a b else allowed c d

theorem subdirectCases :
    ∀ a b c d, subdirect a b c d = true →
      (a, b, c, d) = (true, false, false, true) ∨
      (a, b, c, d) = (true, true, true, true) := by
  decide

theorem diagonal : fibre true false false true = PermutationOrbits.twisted := by
  funext g
  unfold fibre PermutationOrbits.twisted
  split <;> rfl

theorem independent : fibre true true true true = PermutationOrbits.fullPowers := by
  funext g
  unfold fibre PermutationOrbits.fullPowers
  split <;> rfl

def spectrum : Set ℕ :=
  {n | ∃ a b c d, subdirect a b c d = true ∧
    PermutationOrbits.b 6 PermutationOrbits.wreath (fibre a b c d) = n}

theorem maximumTwisted : IsGreatest spectrum 2 := by
  constructor
  · refine ⟨true, false, false, true, rfl, ?_⟩
    rw [diagonal]
    exact PermutationOrbits.cyclotomicFibre.1
  · rintro n ⟨a, b, c, d, h, rfl⟩
    rcases subdirectCases _ _ _ _ h with he | he
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      rw [diagonal, PermutationOrbits.cyclotomicFibre.1]
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      rw [independent, PermutationOrbits.rationalConjugacy.2]
      decide

def originalA : ℚ :=
  PrimeCycles.reciprocalIndex (PermutationOrbits.minIndex 6 PermutationOrbits.wreath)

def originalB : ℕ :=
  PermutationOrbits.b 6 PermutationOrbits.wreath PermutationOrbits.fullPowers

theorem predicted : originalA = 1 / 2 ∧ originalB = 1 := by
  refine ⟨?_, PermutationOrbits.rationalConjugacy.2⟩
  unfold originalA PrimeCycles.reciprocalIndex
  rw [PermutationOrbits.wreathIndex.1]
  norm_num

noncomputable def scale (x : ℝ) : ℝ :=
  x ^ (originalA : ℝ) * (Real.log x) ^ (originalB - 1)

theorem originalScale (x : ℝ) : scale x = Real.sqrt x := by
  rw [scale, predicted.1, predicted.2, Nat.sub_self, pow_zero, mul_one, Real.sqrt_eq_rpow]
  norm_num

theorem obstruction {A B : Type} (w : Interfaces.KummerBoxes A B) (c x₀ : ℝ) :
    ∃ x : ℝ, max x₀ 1 ≤ x ∧ c * scale x < (w.bounded x).card := by
  obtain ⟨x, hx, h⟩ := KummerCount.noOriginalEstimate w c (max x₀ 1)
  exact ⟨x, hx, by rw [originalScale]; exact h⟩

theorem noFiniteLimit {A B : Type} (w : Interfaces.KummerBoxes A B) (c : ℝ) :
    ¬Filter.Tendsto (fun x : ℝ => ((w.bounded x).card : ℝ) / scale x)
      Filter.atTop (nhds c) := by
  intro h
  obtain ⟨x₀, h₀⟩ := Filter.eventually_atTop.1
    (h.eventually (gt_mem_nhds (show c < c + 1 by linarith)))
  obtain ⟨x, hx, hg⟩ := obstruction w (c + 1) x₀
  have hp : 0 < scale x := by
    rw [originalScale]
    apply Real.sqrt_pos_of_pos
    exact lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hx)
  exact (not_lt_of_ge hg.le)
    ((div_lt_iff₀ hp).mp (h₀ x ((le_max_left _ _).trans hx)))

end EffectiveDiscriminantsAndMalle.SexticGrowth

#print axioms EffectiveDiscriminantsAndMalle.SexticGrowth.subdirectCases
#print axioms EffectiveDiscriminantsAndMalle.SexticGrowth.diagonal
#print axioms EffectiveDiscriminantsAndMalle.SexticGrowth.independent
#print axioms EffectiveDiscriminantsAndMalle.SexticGrowth.maximumTwisted
#print axioms EffectiveDiscriminantsAndMalle.SexticGrowth.predicted
#print axioms EffectiveDiscriminantsAndMalle.SexticGrowth.originalScale
#print axioms EffectiveDiscriminantsAndMalle.SexticGrowth.obstruction
#print axioms EffectiveDiscriminantsAndMalle.SexticGrowth.noFiniteLimit
#print axioms EffectiveDiscriminantsAndMalle.SexticGrowth.subdirect
#print axioms EffectiveDiscriminantsAndMalle.SexticGrowth.allowed
#print axioms EffectiveDiscriminantsAndMalle.SexticGrowth.fibre
#print axioms EffectiveDiscriminantsAndMalle.SexticGrowth.spectrum
#print axioms EffectiveDiscriminantsAndMalle.SexticGrowth.originalA
#print axioms EffectiveDiscriminantsAndMalle.SexticGrowth.originalB
#print axioms EffectiveDiscriminantsAndMalle.SexticGrowth.scale
