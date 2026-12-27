import Mathlib
import EffectiveUnlikelyIntersections.ConductorEstimates

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveUnlikelyIntersections.SingularModuli

variable {P : Type*} {ι : Type*}

def ClassOrbit (classNumber : P → ι → ℕ) (e : ℕ)
    (orbit : P → Finset P) : Prop :=
  ∀ p i, classNumber p i ≤ e * (orbit p).card

def ReducedFormHeight (disc : P → ι → ℕ) (ht : P → ι → ℝ) : Prop :=
  ∀ p i, ht p i ≤ 4 * Real.sqrt (disc p i) + 8

def OrderInput (disc h : P → ι → ℕ) : Prop :=
  ∀ p i, ConductorEstimates.OrderEstimate (disc p i) (h p i)

def discCap (e N : ℕ) := 4 * (1000 * (e*N))^4

theorem orbit_estimate {e N : ℕ} {disc h : P → ι → ℕ} {orbit : P → Finset P}
    (cm : ClassOrbit h e orbit) (ord : OrderInput disc h)
    (p : P) (bound : (orbit p).card ≤ N) (i : ι) : disc p i ≤ discCap e N := by
  have step : h p i ≤ e*N := (cm p i).trans (Nat.mul_le_mul_left _ bound)
  exact le_trans (ord p i) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.mul_le_mul_left _ step) 4))

theorem height_estimate {disc : P → ι → ℕ} {ht : P → ι → ℝ}
    (red : ReducedFormHeight disc ht) {D : ℕ} (p : P) (I : Finset ι)
    (b : ∀ i ∈ I, disc p i ≤ D) :
    ∑ i ∈ I, ht p i ≤ I.card * (4 * Real.sqrt D + 8) := by
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ ?_
  intro i hi
  refine (red p i).trans ?_
  have hh : Real.sqrt (disc p i) ≤ Real.sqrt D := Real.sqrt_le_sqrt (by exact_mod_cast b i hi)
  linarith only [hh]

theorem coordinate_constant {S : Type*} (p : S) (θ : S → P) (i : ι)
    (degree field : ℕ) (C : Finset S) (hC : C.card ≤ degree)
    (labels : Finset P) (hl : ∀ x ∈ labels, ∃ c ∈ C, θ c = x)
    (h : P → ι → ℕ) (disc : P → ι → ℕ)
    (orbit : h (θ p) i ≤ field * labels.card)
    (ord : OrderInput disc h) : disc (θ p) i ≤ discCap field degree := by
  have hs := (Finset.card_le_card_of_surjOn θ hl).trans hC
  have hdeg := orbit.trans (Nat.mul_le_mul_left _ hs)
  exact le_trans (ord _ _) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.mul_le_mul_left _ hdeg) 4))

def modularTwo (x y : ℤ) : ℤ :=
  x^3 + y^3 - x^2*y^2 + 1488*x*y*(x+y) - 162000*(x^2+y^2)
    + 40773375*x*y + 8748000000*(x+y) - 157464000000000

def modularThree (x y : ℤ) : ℤ :=
  x^4 + y^4 - x^3*y^3 + 2232*x^2*y^2*(x+y) + 2587918086*x^2*y^2
    - 1069956*x*y*(x^2+y^2) + 36864000*(x^3+y^3)
    + 8900222976000*x*y*(x+y) + 452984832000000*(x^2+y^2)
    - 770845966336000000*x*y + 1855425871872000000000*(x+y)

theorem modular_examples :
    modularTwo 0 54000 = 0 ∧ modularTwo 1728 287496 = 0 ∧
    modularThree 0 (-12288000) = 0 ∧ modularThree 8000 8000 = 0 := by
  norm_num [modularTwo, modularThree]

end EffectiveUnlikelyIntersections.SingularModuli

#print axioms EffectiveUnlikelyIntersections.SingularModuli.orbit_estimate
#print axioms EffectiveUnlikelyIntersections.SingularModuli.height_estimate
#print axioms EffectiveUnlikelyIntersections.SingularModuli.coordinate_constant
#print axioms EffectiveUnlikelyIntersections.SingularModuli.modular_examples
