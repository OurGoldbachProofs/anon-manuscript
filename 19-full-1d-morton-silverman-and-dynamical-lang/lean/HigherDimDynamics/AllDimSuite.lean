import HigherDimDynamics.BakerIteratePN
import HigherDimDynamics.ProductVojtaPN
import HigherDimDynamics.LocalExpansion
import HigherDimDynamics.CanonicalFamilies
import HigherDimDynamics.AllDegreePhase
import HigherDimDynamics.BoundaryDichotomy

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace HigherDimDynamics.AllDimSuite

open CanonicalFamilies LocalExpansion ProductVojtaPN

variable {X Y R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A small-height window can be counted by local expansion rather
than by a height-ball enumeration. Its longer orbit gap follows. -/
theorem expansionGap {N d B : ℕ} (hd : 2 ≤ d)
    (f : X → X) (h : X → R) {q ε : R} (hq : 1 < q)
    (eqn : ∀ y, h (f y) = q*h y) (x : X) (hn : 0 ≤ h x)
    (S : Finset X) (pool : ∀ y, h y ≤ ε → y ∈ S)
    (a : LocalData S R (d^N)) {H w loss : R}
    (step : BranchStep a (depth d B)) (hw : 0 ≤ w) (large : loss < w)
    (mass : H ≤ (B : R) * w) (gain : a.gain = (↑(d-1 : ℕ) : R) * w)
    (outside : a.upper - a.lower ≤ H + loss)
    (small : q^(d^(N*depth d B))*h x ≤ ε) :
    h x = 0 ∧ RepeatBy f x (d^(N*depth d B)) := by
  have card := localBound hd a step hw large mass gain outside
  rw [Fintype.card_coe] at card
  have hit : RepeatBy f x (d^(N*depth d B)) := by
    apply boundedOrbit f x S card
    intro i hi
    apply pool
    rw [scale f h q eqn]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq.le hi) hn).trans small
  exact ⟨repeatedZero hq f h eqn x hit, hit⟩

/-- Applying the single union inequality after paying for the
high-incidence primes with the filtration. -/
theorem productBarrier {Ω V : Type*} (v : TruncatedInput Ω R)
    (pool good : Finset Ω) (cost : Ω → R) {L fixed H target T : R}
    (nn : ∀ x ∈ pool, 0 ≤ cost x) (sub : good ⊆ pool) (ne : good.Nonempty)
    (budget : ∑ x ∈ pool, cost x ≤ (good.card : R) * L)
    (avoid : ∀ x ∈ good, ¬ v.exceptional x)
    (high : ∀ x ∈ good, target ≤ v.segre x)
    (s : Finset V) (weight order : V → R) (pos : 0 < T)
    (loc : ∀ i ∈ s, T*weight i ≤ order i)
    (det : ∑ i ∈ s, order i ≤ T*H)
    (split : ∀ x ∈ good, v.trunc x ≤ fixed + (∑ i ∈ s, weight i) + cost x) :
    target ≤ 2 * (v.disc + (fixed+H) + L + v.constant) := by
  have h := le_of_mul_le_mul_left (denseWeight s weight order loc det) pos
  apply gridObstruction v pool good cost nn sub ne budget avoid high
  intro x hx
  linarith only [split x hx,h]

theorem noSevenTurn (e i : ℕ) (he : 0 < e) : i*(2*e) ≠ 7*e := by
  intro h
  exact AllDegreePhase.noDoublingOdd (n := 3) (by decide : 7 = 2*3+1) he i h

theorem strictImpossible {q e n t g : ℕ} (hq : 1 < q) (he : 3 ≤ e) (hn : 1 ≤ n)
    (rh : (t+2*g)*(q-1) ≤ 2*(q-1)) (mult : Fin t → ℕ)
    (val : Fin t → ℕ → ℕ)
    (prim : ∀ x, ∃ i j, val x i = val x j + 1)
    (graph : ∀ x i L, ∃ b, mult x ∣ b ∧ (L ≤ val x i ∨ val x i = b))
    (bez : e*n = ∑ i, mult i) : False := by
  exact BoundaryDichotomy.complement hq he hn rh mult
    (fun x => BoundaryDichotomy.primitiveOrder (val x) (prim x) (graph x)) bez

#print axioms expansionGap
#print axioms productBarrier
#print axioms noSevenTurn
#print axioms strictImpossible
end HigherDimDynamics.AllDimSuite
