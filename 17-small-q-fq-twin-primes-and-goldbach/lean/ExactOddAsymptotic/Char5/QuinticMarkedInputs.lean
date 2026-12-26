import ExactOddAsymptotic.Char5.QuinticInputs
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ExactOddAsymptotic.Char5.QuinticMarkedInputs

open Polynomial
noncomputable section

/-- A test on two degree partitions. The discrepancy is supplied as a functional
on these tests, once for each orientation. -/
abbrev Test := Multiset ℕ → Multiset ℕ → ℝ
abbrev Family (k : Type*) [Field k] := ℝ → ℕ → k → k[X] → Test → ℝ

variable {k : Type*} [Field k]

def admissible (n : ℕ) (s : k) (h : k[X]) : Prop :=
  s ≠ 0 ∧ h ≠ 0 ∧ (h - C (1-s) * X^n).natDegree < n

/-- Uniform absolute bound in the order of limits used by the rough sieve.
The predicate permits tests to depend on the degree and the target. -/
def estimate (D : Family k) (tests : ℕ → Test → Prop) (B : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ κ : ℝ, 0 < κ → κ < δ →
    ∃ N : ℕ, ∀ n ≥ N, ∀ (s : k) (h : k[X]), admissible n s h →
    ∀ f, tests n f → |D κ n s h f| ≤ B + ε

def mass (n : ℕ) (t : Multiset ℕ) : ℝ := (t.sum : ℝ) / n

def sign (m t : Multiset ℕ) : ℝ := (-1 : ℝ) ^ (m.card - t.card)

/-- Repeated choices of parts of equal degree have their full multiplicities. -/
def signed (b : Multiset ℕ → ℝ) (m : Multiset ℕ) : ℝ :=
  (m.powerset.map (fun t => b t * sign m t)).sum

def unsigned (b : Multiset ℕ → ℝ) (m : Multiset ℕ) : ℝ :=
  (m.powerset.map b).sum

def prime : Test := fun x y => if x.card = 1 ∧ y.card = 1 then 1 else 0

/-- Unsigned comparison strictly below one half, with joint type weights. -/
def ComparisonInput (D : Family k) : Prop :=
  ∀ η : ℝ, 0 < η → estimate D (fun n f =>
    ∃ b : Test, (∀ t y, |b t y| ≤ 1) ∧
      (∀ t y, b t y ≠ 0 → mass n t ≤ 1/2 - η) ∧
      f = fun x y => unsigned (fun t => b t y) x) 0

/-- The two alternatives for minimal-prime deletion, on a fixed interval.
The second alternative uses a smallest part below every active mark. -/
def MinimalInput (D : Family k) : Prop :=
  ∀ d η : ℝ, 0 < d → 0 < η → estimate D (fun n f =>
    ∃ a b : Multiset ℕ → ℝ, (∀ x, |a x| ≤ 1) ∧ (∀ t, |b t| ≤ 1) ∧
      (∀ x, a x ≠ 0 → ∃ r ∈ x, (r : ℝ) < d*n) ∧
      (∀ t, b t ≠ 0 → d + 2*mass n t ≤ 1-η ∧
        (d ≤ (1+mass n t)/4-η ∨
          ∀ x, a x ≠ 0 → ∃ r ∈ x, (r : ℝ) < mass n t * n)) ∧
      f = fun x y => a x * signed b y) 0

/-- The tie convention, when used, is included in the bounded subset weight. -/
def HalfInput (D : Family k) : Prop :=
  estimate D (fun n f =>
    ∃ a b : Multiset ℕ → ℝ, (∀ t, |a t| ≤ 1) ∧ (∀ t, |b t| ≤ 1) ∧
      (∀ t, a t ≠ 0 → mass n t ≤ 1/2) ∧
      (∀ t, b t ≠ 0 → mass n t ≤ 9/20) ∧
      f = fun x y => unsigned a x * signed b y) 0

def piecewiseAffine (a : ℝ → ℝ) : Prop :=
  (∃ B : ℝ, ∀ u ∈ Set.Icc (0 : ℝ) 1, |a u| ≤ B) ∧
  ∃ t : Finset ℝ, ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ 1 →
    (∀ z ∈ t, z ≤ x ∨ y ≤ z) →
    ∃ c d : ℝ, ∀ u ∈ Set.Ioo x y, a u = c*u+d

def high (η u v : ℝ) : Prop :=
  17/50 ≤ u ∧ u ≤ v ∧ v ≤ 11/20 ∧ 2*v+3*u-2 ≥ η ∧
  4*v+3*u-3 ≥ η ∧ 9*v+2*u-5 ≥ η ∧ 1-3*v+2*u ≥ η

def doubleCusp (η u v : ℝ) : Prop :=
  1/3 ≤ u ∧ u ≤ v ∧ v ≤ 19/40 ∧ 5*v+2*u ≥ 3+η

def fourthMoment (η u v : ℝ) : Prop :=
  1/3 ≤ u ∧ u ≤ v ∧ v ≤ 19/40 ∧ v ≤ 4*u-1 ∧ 5*v+2*u ≤ 3 ∧
  14*u+8*v ≥ 9+η ∧ u+6*v ≥ 3+η

/-- Product-weight versions of the three spectral deletions, one at a time. -/
def RegionInput (D : Family k) (region : ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ a b : ℝ → ℝ, piecewiseAffine a → piecewiseAffine b →
    (∀ u v, a u ≠ 0 → b v ≠ 0 → region η u v) →
    estimate D (fun n f => f = fun x y =>
      signed (fun t => a (mass n t)) x * signed (fun t => b (mass n t)) y) 0

def SpectralInputs (D : Family k) : Prop :=
  RegionInput D high ∧ RegionInput D doubleCusp ∧ RegionInput D fourthMoment

def kernelTest (n : ℕ) (F : ℝ → ℝ → ℝ) : Test := fun x y =>
  signed (fun t => signed (fun r => F (mass n t) (mass n r)) y) x

def compressed (c b : ℝ) (g : ℝ → ℝ) (u v : ℝ) : ℝ :=
  if 1/3 ≤ u ∧ u < 19/40 ∧ 1/3 ≤ v ∧ v < 19/40 then
    (u-c)*(v-c) - g u*(v-1/3) - g v*(u-1/3) - b
  else 0

/-- Difference of *evaluations*, so there is no implicit linearity assumption. -/
def difference (D : Family k) (F : ℝ → ℝ → ℝ) : Family k :=
  fun κ n s h _ => D κ n s h prime - D κ n s h (kernelTest n F)

def CompressionInput (D : Family k) : Prop :=
  ∀ c b η : ℝ, 0 < c → 0 < η → ∀ g : ℝ → ℝ, piecewiseAffine g →
    (∀ u, g u ≠ 0 → 1/3 ≤ u ∧ u ≤ 3/8-η) →
    estimate (difference D (compressed c b g)) (fun _ f => f = prime) 0

/-- Transfer a uniform kernel estimate to the ordered prime-pair test. -/
theorem transfer (D : Family k) (F : ℝ → ℝ → ℝ) (B : ℝ)
    (identity : estimate (difference D F) (fun _ f => f = prime) 0)
    (bound : estimate D (fun n f => f = kernelTest n F) B) :
    estimate D (fun _ f => f = prime) B := by
  intro ε hε
  obtain ⟨d, hd, hd'⟩ := identity (ε/2) (half_pos hε)
  obtain ⟨e, he, he'⟩ := bound (ε/2) (half_pos hε)
  refine ⟨min d e, lt_min hd he, ?_⟩
  intro κ hk h
  obtain ⟨m, hm⟩ := hd' κ hk (lt_min_iff.mp h).1
  obtain ⟨l, hl⟩ := he' κ hk (lt_min_iff.mp h).2
  refine ⟨max m l, ?_⟩
  intro n hn s a ha f hf
  change f = prime at hf
  subst f
  have h₁ := hm n (le_trans (le_max_left _ _) hn) s a ha prime rfl
  have h₂ := hl n (le_trans (le_max_right _ _) hn) s a ha (kernelTest n F) rfl
  unfold difference at h₁
  have h₃ := abs_sub_le (D κ n s a prime) (D κ n s a (kernelTest n F)) 0
  rw [sub_zero, sub_zero] at h₃
  linarith only [h₁, h₂, h₃]

end
end ExactOddAsymptotic.Char5.QuinticMarkedInputs
