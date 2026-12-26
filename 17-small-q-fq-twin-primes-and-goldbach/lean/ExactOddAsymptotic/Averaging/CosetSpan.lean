import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ExactOddAsymptotic.Averaging.CosetSpan

/-!
The predicate may be membership of a linear image in a fixed subspace.
Only two one-factor tests on the reduced basis enter the four-factor proof.
Degrees and shift bounds in this module are inclusive.
-/
variable {R : Type*} [CommRing R]

def LiftTest (X Q : R) (b : Fin 5 → R) (lo d : ℕ) (P : R → Prop) : Prop :=
  ∀ (w : R) (h : ℕ), d + 4 ≤ lo + h →
    (∀ i : Fin 5, ∀ j : ℕ, 5*j ≤ h → P (w * b i * X^(5*j))) →
    ∀ k : ℕ, k + d ≤ lo + h → P (w * Q * X^k)

def FillTest (X : R) (b : Fin 5 → R) (lo d : ℕ) (P : R → Prop) : Prop :=
  ∀ (w : R) (h : ℕ), d + 4 ≤ lo + h →
    (∀ i : Fin 5, ∀ j : ℕ, j ≤ h → P (w * b i * X^j)) →
    ∀ k : ℕ, k ≤ lo + h → P (w * X^k)

/-- First lift a multiple of the modulus, then fill three ordinary intervals. -/
theorem fourFactors {X Q : R} {b : Fin 5 → R} {lo d h : ℕ} {P : R → Prop}
    (liftStep : LiftTest X Q b lo d P) (fillStep : FillTest X b lo d P)
    (room : 2*d+4 ≤ 2*lo+20*h) (base : lo ≤ d)
    (input : ∀ i j k l : Fin 5, ∀ s : ℕ, s ≤ 4*h →
      P (b i * b j * b k * b l * X^(5*s))) :
    ∀ s : ℕ, s + d ≤ 4*lo+20*h → P (Q * X^s) := by
  let r := lo + 20*h - d
  have er : d + r = lo + 20*h := by unfold r; omega
  have one (i j k : Fin 5) (s : ℕ) (hs : s ≤ r) :
      P (Q * b i * b j * b k * X^s) := by
    rw [show Q * b i * b j * b k = b i * b j * b k * Q by ring]
    exact liftStep (b i*b j*b k) (20*h) (by omega)
      (fun l t ht => input i j k l t (by omega)) s (by omega)
  have two (i j : Fin 5) : ∀ s : ℕ, s ≤ lo + r → P (Q * b i * b j * X^s) :=
    fillStep (Q*b i*b j) r (by omega) (one i j)
  have three (i : Fin 5) : ∀ s : ℕ, s ≤ lo + (lo + r) → P (Q * b i * X^s) :=
    fillStep (Q*b i) (lo+r) (by omega) (two i)
  exact fun s hs => fillStep Q (lo+(lo+r)) (by omega) three s (by omega)

theorem separateShifts (s h : ℕ) (hs : s ≤ 4*h) :
    ∃ i j k l : ℕ, i ≤ h ∧ j ≤ h ∧ k ≤ h ∧ l ≤ h ∧ s = i+j+k+l := by
  exact ⟨min s h, min (s-h) h, min (s-2*h) h, s-3*h, by omega⟩

/-- Inclusive lengths, with one factor of the modulus restored. -/
theorem slack (a l e h : ℕ) (he : 1 ≤ e) (hel : 10*e ≤ l)
    (ha : 9*l + 50*e ≤ 2*a) (hh : a ≤ 4*l + 5*e + 5*(h+1)) :
    2*(5*l)+4 ≤ 2*(4*l-e)+20*h ∧
    4*a ≤ 4*(4*l-e)+20*h+44*e ∧ 2*e ≤ h := by omega

/-- The index fixes the sum of the five leading degrees. -/
theorem lastDegree (l e a b c d f : ℕ)
    (sum : a+b+c+d+f = 20*l+10)
    (h₁ : 4*l ≤ a+e) (h₂ : 4*l ≤ b+e)
    (h₃ : 4*l ≤ c+e) (h₄ : 4*l ≤ d+e) :
    f ≤ 4*l+4*e+10 := by omega

theorem polarized (a b c d x : R) :
    (x+a+b+c+d)^4 -
    ((x+a+b+c)^4+(x+a+b+d)^4+(x+a+c+d)^4+(x+b+c+d)^4) +
    ((x+a+b)^4+(x+a+c)^4+(x+a+d)^4+(x+b+c)^4+(x+b+d)^4+(x+c+d)^4) -
    ((x+a)^4+(x+b)^4+(x+c)^4+(x+d)^4) + x^4 = 24*a*b*c*d := by ring

end ExactOddAsymptotic.Averaging.CosetSpan
