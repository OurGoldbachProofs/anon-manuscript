import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SpectralBudget

theorem openGap (p v : ℝ) (hv : v ≤ 1/8) (hp : 1/2 < p) :
    1/4 < min (p/2) (min (p-2*v) (1-4*v)) := by
  simp only [lt_min_iff]
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem absorber (p t : ℝ) (ht : 0 ≤ t) (hp : 2+3*t ≤ 4*p) :
    1/4 ≤ p/2-6*t/100 ∧ 1/4 ≤ p-1/4-6*t/100 := by
  constructor <;> linarith

theorem fourLoss (p u v l : ℝ) (hl : 0 ≤ l) (hp : 1/2 ≤ p)
    (hv : v ≤ 1/8) (hs : u+2*v ≤ 1/4-36*l)
    (h : min (p/2) (p-2*v) ≤ u+2*v+35*l) : l = 0 := by
  rcases min_le_iff.mp h with h' | h' <;> linarith

theorem fiveLimits (u w s d e p x t : ℝ)
    (hs : s ≤ u) (he : 0 ≤ e) (hp : 0 ≤ p) (hx : 0 ≤ x)
    (ht : t ≤ w) (hd : -(4*w)/3 ≤ d) (hw : 0 ≤ w)
    (hu : u+w ≤ 1/20)
    (hr : 0 ≤ -4/5+6*u+10*s-8*e-11*p-3*x+5*t+5*w/2-2*d) :
    w = 0 ∧ u = 1/20 ∧ d = 0 ∧ s = u := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem pairs (w d b c f g l : ℝ)
    (hb : 4/5-w-11*l ≤ 2/5+d+b)
    (hc : 4/5-w-11*l ≤ 2/5+d+c)
    (hf : 4/5-w-11*l ≤ 2/5+d+f)
    (hg : 4/5-w-11*l ≤ 2/5+d+g)
    (hall : 2/5+d+b+c+f+g ≤ 2) (hm : d ≤ 0) :
    -11*l ≤ w ∧ -(4*w+44*l)/3 ≤ d := by
  constructor <;> linarith

theorem rotate (u w d s e p x : ℝ) :
    let H := 2*(u-e)+2*s-3*p-x
    let z := 6/5+w+2*u+4*s-3*e-4*p-x
    H-(4/5-w)/2+2*z-2-2*(2/5+d) =
      -4/5+6*u+10*s-8*e-11*p-3*x+5*w/2-2*d := by
  dsimp
  ring

theorem finalLedger (u w d s e p x l : ℝ) (hl : 0 < l)
    (hw : -11*l ≤ w) (hd : -(4*w+44*l)/3 ≤ d)
    (hs : s ≤ u+6*l) (he : 0 ≤ e) (hp : 0 ≤ p) (hx : 0 ≤ x)
    (hu : u+w ≤ 1/20-36*l) :
    -4/5+6*u+10*s-8*e-11*p-3*x+5*w/2-2*d+335*l < -32*l := by
  linarith

theorem endpointCount (s m : ℕ) (hs : 1 ≤ s) (hs' : s ≤ 8) (hm : 1 ≤ m) :
    (s - 1) + (s - m) + 1 ≤ 15 := by omega

theorem projectionBound (A B T : ℝ)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (h : A-6*T+B = 0)
    (hc : T^2 ≤ A*B) : B ≤ 36*A := by
  by_contra! hg
  have h₀ : 0 < B := by linarith
  have ht' : B^2 ≤ (6*T)^2 := by
    exact pow_le_pow_left₀ hb (by linarith) _
  linarith only [ht', hc, mul_pos h₀ (sub_pos.mpr hg)]

theorem hsCost (x : ℝ) (h : x ≤ 19/8) :
    (x-2-1) ≤ -5/8 ∧ (1+(x-2-1))/2 ≤ 3/16 := by
  constructor <;> linarith

theorem lossChain :
    let i : ℕ := 5+1+2
    let steps := 2*i
    let pairsCost := 2*steps+1
    let degree := 2*pairsCost
    let paths := 2*degree+1
    degree = 66 ∧ paths = 133 ∧ degree+2*paths+3 = 335 := by decide

end SpectralBudget
#print axioms SpectralBudget.openGap
#print axioms SpectralBudget.absorber
#print axioms SpectralBudget.fourLoss
#print axioms SpectralBudget.fiveLimits
#print axioms SpectralBudget.pairs
#print axioms SpectralBudget.rotate
#print axioms SpectralBudget.finalLedger
#print axioms SpectralBudget.endpointCount
#print axioms SpectralBudget.projectionBound
#print axioms SpectralBudget.hsCost
#print axioms SpectralBudget.lossChain
