import AffineShiftedStrip.ThreeStep.Elimination
import AffineShiftedStrip.ThreeStep.DualLow
import AffineShiftedStrip.ThreeStep.DualHigh
import AffineShiftedStrip.ThreeStep.WeylMoments
import AffineShiftedStrip.ThreeStep.Stationary
import AffineShiftedStrip.ThreeStep.EnergyTotal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000

namespace AffineShiftedStrip.ThreeStep
noncomputable section
open Finset

def saving (ξ : ℝ) := (3-20*ξ)/1000000

theorem band (ξ : ℝ) (hl : 1/7 ≤ ξ) (hh : ξ < 3/20) :
    0 < saving ξ ∧ saving ξ < 1/8000 ∧ 2*(1+ξ) + 100000*saving ξ = 23/10 ∧
      (17:ℝ)/151 < ξ := by
  unfold saving
  constructor
  · linarith
  exact ⟨by linarith,by ring,by linarith⟩

/-- The analytic input for a single signed block after taking the
half-difference average. The low-frequency term is kept separate. -/
def Block (ξ u : ℝ) : Prop :=
  u ≤ -(1/8000) ∨
    ∃ x b z r L t l g p a k S T d e X Y H D : ℝ,
    x ≤ ξ ∧ 1 ≤ 8*x ∧ 0 ≤ z ∧ z ≤ r ∧ r+2*t ≤ L ∧
    0 ≤ t ∧ 0 ≤ p ∧ 0 ≤ g ∧ 0 ≤ l ∧ a=2*b-z ∧
    (g+l+p ≤ b ∧ z ≤ 2*b ∧ z ≤ 2*(g+l+p)) ∧ Cap L t k ∧
    (let c := saving ξ;
      (2*u ≤ 2*x-2*b+z-l-k ∧ 2*x+z+2*c ≤ 2*b+l+k) ∨
      (2*b+l+k ≤ 2*x+z+2*c ∧
        (((2*x ≤ k ∨ 2*x ≤ r) ∧ Coarse x b z r L l k u) ∨
         (5 ≤ 12*L ∧ 1 ≤ 8*(L-2*t) ∧ Coarse x b z r L l k u) ∨
         Coarse x b z r L l (2*x) u ∨
          (6*e ≤ 6*(-3+3*x+b+L-2*t-g)-r+z ∧ Original x b z r L l p k S d e u ∧
           Edges x b p a l k S T d e X Y u ∧ Walk x b a l r z p T d X Y H D))))

theorem block_bound (ξ u : ℝ) (hl : 1/7 ≤ ξ) (hh : ξ < 3/20) (data : Block ξ u) :
    u ≤ -saving ξ := by
  rcases data with h | ⟨x,b,z,r,L,t,l,g,p,a,k,S,T,d,e,X,Y,H,D,hx,lo,hz,hr,hL,ht,
    hp,hg,he,ha,mask,cap,br⟩
  · exact h.trans (neg_le_neg (band ξ hl hh).2.1.le)
  exact lp x b z r L t l g p a k S T d e X Y u (saving ξ) H D
    (by unfold saving; linarith) lo (band ξ hl hh).1 hz hr hL ht hp hg he ha mask cap br

/-- The finite signed-deletion inequality. The weights absorb the
subpower factors and multiplicities; each summand is already averaged. -/
theorem signedDeletion {ι : Type*} (s : Finset ι) (ξ Q : ℝ) (w u : ι → ℝ)
    (A : ι → ℂ) (hl : 1/7 ≤ ξ) (hh : ξ < 3/20) (hQ : 1 ≤ Q)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ha : ∀ i ∈ s, ‖A i‖ ≤ w i * Q ^ (u i))
    (hb : ∀ i ∈ s, Block ξ (u i)) :
    (∑ i ∈ s, ‖A i‖) ≤ (∑ i ∈ s, w i) * Q ^ (-saving ξ) := by
  rw [sum_mul]
  exact sum_le_sum fun i hi => (ha i hi).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ
      (block_bound ξ (u i) hl hh (hb i hi))) (hw i hi))

theorem top_saving (s K u : ℝ) (hs : 1 ≤ s) (hh : s < 12/7)
    (top : Top s K 0) (mix : 4*u ≤ 2*(s-3) ∨ 4*u ≤ 2*K+s-2) :
    u < 0 := by
  rcases pure_top s K u hs top mix with h|h <;> linarith

theorem typeII (ξ h r j : ℝ) (h0 : 0 < h) (hi : ξ < 3/20)
    (hj : j ≤ 2*ξ*h) (hw : 3/16*(4*h) ≤ r ∧ r ≤ 61/200*(4*h)) :
    109/50*h ≤ 4*h-2*j-r ∧ h < 4*h-2*j-r ∧ h+r+2*j < 4*h := by
  have e := mul_lt_mul_of_pos_right hi h0
  constructor
  · linarith [hw.2]
  constructor <;> linarith [hw.2]

theorem conditional_transfer (a x u ε : ℝ) (he' : ε < 4)
    (ha : (4-ε)/(12-2*ε) < a) (hh : a < 1/2)
    (short : 2*u ≤ (1-2*a)*x-1) (spectral : 4*u ≤ 4-ε-4*a*x) : u < 0 := by
  have h : 0 < 12-2*ε := by linarith
  have hp : 0 ≤ a := (div_nonneg (by linarith) h.le).trans ha.le
  have t := PrimeMoments.interpolation a x u ε hp (by linarith) short spectral
  linarith [(div_lt_iff₀ h).mp ha]

abbrev DigitPair (J : ℕ) := Fin J → ZMod 3 × ZMod 3

/-- The remainders in the two equations may depend on the full earlier
prefix of both sequences. Once the first difference is fixed, no choice
of the J new digit pairs remains. -/
theorem triangular_count {J : ℕ} (θ u v : ZMod 3) (ht : θ ≠ 0)
    (hu : u ≠ 0 ∨ v ≠ 0) (he : (-2)*(u+v)=0)
    (F : DigitPair J → DigitPair J)
    (tri : ∀ a b i, (∀ j < i, a j = b j) → F a i = F b i)
    (s : Finset (DigitPair J))
    (sol : ∀ a ∈ s, ∀ i, θ*(2*v)*(a i).1 + (F a i).1 = 0 ∧
      θ*(2*u)*(a i).2 + (F a i).2 = 0) :
    s.card ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := first_difference (fun _ _ => mul_eq_zero.mp) u v hu (by decide) he
  rw [card_le_one]
  intro a ha b hb
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hb' := sol b hb i
    rw [← tri a b i ih] at hb'
    exact Prod.ext_iff.mpr (triangular_pair (fun _ _ => mul_eq_zero.mp) _ _ _ _ _ _ _ _
      (mul_ne_zero ht h₂) (mul_ne_zero ht h₁) (sol a ha i).1 hb'.1 (sol a ha i).2 hb'.2)

end
end AffineShiftedStrip.ThreeStep
