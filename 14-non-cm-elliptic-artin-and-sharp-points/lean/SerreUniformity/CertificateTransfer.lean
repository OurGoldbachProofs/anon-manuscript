import SerreUniformity.DiscriminantSaving
import SerreUniformity.SymplecticImages
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformity.CertificateTransfer

open DiscriminantSaving ShortWitness SymplecticImages

/-- A version with real heights. The lower comparison is valid away
from the base divisor. The additive constant has been prescribed. -/
theorem generalTypeOpen {m hK hA loss disc c : ℝ}
    (hm : 1 ≤ m) (hh : 0 ≤ hA) (hl : 0 ≤ loss)
    (hsec : hA ≤ m*hK + loss) (hc : c ≤ -(disc+loss+1))
    (hV : hK ≤ disc + hA/(2*m) + c) : False := by
  have hp : 0 < 2*m := by linarith
  have hs := (le_div_iff₀ hp).mp (show hK - disc - c ≤ hA/(2*m) by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hc hp.le, mul_nonneg (sub_nonneg.mpr hm) hl]

def traceAlternatives (p : ℕ) (x : Ledger) (δ : ℝ) : Prop :=
  (pays x 12 δ ∧ (p:ℝ) ≤ 2*gm δ 6 (x.d+x.u)) ∨
  (pays x 16 δ ∧ (p:ℝ) ≤ gm δ 16 (x.d+x.u)) ∨
  (pays x 24 δ ∧ (p:ℝ) ≤ gm δ 8 (x.d+x.u))

/-- The input at levels above 37 consists of the normalizer reduction
and the finite coset construction, including the local different. -/
theorem rationalBound (p : ℕ) (h : LogIntervals) (x : Ledger)
    (hQ : x.D = 0) (hd : x.d = 1) (hs : x.R ≤ Real.log 6)
    (full : Prop) (reduction : 37 < p → ¬ full → ∃ δ, traceAlternatives p x δ)
    (hn : ¬full) : (p:ℝ) ≤ (86/5)*(x.R+x.T+x.U)+142 := by
  by_cases hp : 37 < p
  · obtain ⟨δ,hδ⟩ := reduction hp hn
    have hl := cancellation x h hδ
    rw [hQ, hd, Nat.cast_one] at hl
    exact le_trans hl (rationalCut h hs x.half)
  · have ht : (p:ℝ) ≤ 37 := by exact_mod_cast le_of_not_gt hp
    linarith [x.small,x.half,x.thirds]

/-- In a model supported on the three marked fibres, the pole radical
has weight at most the height divided by the exceptional prime. -/
theorem threeMarkBound {p h R T U : ℝ} (large : 41 ≤ p)
    (hT : 0 ≤ T) (hs : R ≤ 18/10) (pole : p*T ≤ h)
    (zeros : U ≤ 2*h+7/10) (cost : p ≤ combined 0 R T U 1) :
    p ≤ 35*h+185 := by
  unfold combined at cost
  have h1 : 41*T ≤ h := le_trans (mul_le_mul_of_nonneg_right large hT) pole
  linarith

/-- A separate simultaneous proximity estimate is needed here.
The logarithm of the constant includes the common divisor loss. -/
theorem proximityTransfer {p h r C : ℝ}
    (abcBound : h ≤ C + (1001/1000)*r)
    (proximity : r ≤ (499/500)*h) (cost : p ≤ (86/5)*r+142) :
    p ≤ (86/5)*(499000/501)*C+142 := by
  linarith

/-- Use both the degree bound and the single-level height estimates.
No sign character is required over a totally imaginary field. -/
theorem fixedField {p : ℕ} {C B S N P : ℝ} {large determinant full : Prop}
    (uniform : ¬ large → (p:ℝ) ≤ C)
    (byCases : ¬ large → (p:ℝ) ≤ B ∨ (p:ℝ) ≤ S ∨ (p:ℝ) ≤ N)
    (cyclo : ¬determinant → (p:ℝ) ≤ P)
    (combine : large → determinant → full) (hn : ¬full) :
    (p:ℝ) ≤ max P (min C (max B (max S N))) := by
  by_cases hd : determinant
  · have h : ¬large := fun h => hn (combine h hd)
    apply le_max_of_le_right
    refine le_min (uniform h) ?_
    rcases byCases h with b | s | n
    · exact le_max_of_le_left b
    · exact le_max_of_le_right (le_max_of_le_left s)
    · exact le_max_of_le_right (le_max_of_le_right n)
  · exact le_max_of_le_left (cyclo hd)

/-- An invariant plane either carries a nondegenerate form or occurs
together with a multiplier-dual quotient. -/
structure PlaneTest where
  stable : Prop
  isotropic : Prop
  factor : ℕ → Prop
  repeated : Prop
  plane : stable → isotropic ∨ factor 5
  atSeventeen : stable → factor 17
  paired : stable → isotropic → factor 17 → repeated

theorem excludePlane (w : PlaneTest) (detFive : ¬w.factor 5) (simple : ¬w.repeated) :
    ¬ w.stable := by
  intro h
  exact simple (w.paired h ((w.plane h).resolve_right detFive) (w.atSeventeen h))

theorem fourfoldTwentyNine (c : HallCases) (w : PlaneTest)
    (h : c.transvection) (hb : ¬ c.blocks)
    (hr : c.reducible → ∃ i : ℕ, (i = 2 ∨ i = 4) ∧ (i = 2 ∨ i = 3) ∧
      (i = 2 → w.stable))
    (detFive : ¬w.factor 5) (simple : ¬w.repeated) : c.containsSp := by
  rcases c.theoremOfHall h with r | b | s
  · obtain ⟨i,hi,hj,hw⟩ := hr r
    exact (excludePlane w detFive simple (hw (by omega))).elim
  · exact (hb b).elim
  · exact s

theorem noQuadraticQuotient {D : ℤ}
    (hs : D = -1 ∨ D = 2 ∨ D = -2)
    (h3 : D % 3 = 1) (h5 : D^2 % 5 = 1) : False := by
  rcases hs with rfl | rfl | rfl
  · norm_num at h3
  · norm_num at h3
  · norm_num at h5

theorem jointThree {i : ℕ} (h : i = 3) (h' : i = 1 ∨ i = 2) : False := by omega

theorem jointFour {i : ℕ} (h : i = 4) (h' : i = 2 ∨ i = 1) : False := by omega

end SerreUniformity.CertificateTransfer

#print axioms SerreUniformity.CertificateTransfer.generalTypeOpen
#print axioms SerreUniformity.CertificateTransfer.rationalBound
#print axioms SerreUniformity.CertificateTransfer.threeMarkBound
#print axioms SerreUniformity.CertificateTransfer.proximityTransfer
#print axioms SerreUniformity.CertificateTransfer.fixedField
#print axioms SerreUniformity.CertificateTransfer.excludePlane
#print axioms SerreUniformity.CertificateTransfer.fourfoldTwentyNine
#print axioms SerreUniformity.CertificateTransfer.noQuadraticQuotient
#print axioms SerreUniformity.CertificateTransfer.jointThree
#print axioms SerreUniformity.CertificateTransfer.jointFour
