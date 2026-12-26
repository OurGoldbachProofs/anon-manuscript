import AffineShiftedStrip.CartierDeletion.TernarySignedDeletion
import AffineShiftedStrip.CartierDeletion.DualLow
import AffineShiftedStrip.CartierDeletion.DualHigh
import AffineShiftedStrip.ThreeStep.Results

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000

namespace AffineShiftedStrip.CartierDeletion
noncomputable section
open Finset

def saving (ξ : ℝ) := (9-58*ξ)/100000000

theorem band (ξ : ℝ) (hl : 1/7 ≤ ξ) (hh : ξ < 9/58) :
    0 < saving ξ ∧ saving ξ < ThreeStep.saving (1/7) ∧
    2*(1+ξ) + (100000000/29)*saving ξ = 67/29 := by
  unfold saving ThreeStep.saving
  exact ⟨by linarith, by linarith, by ring⟩

/-- The low band is a block from the original three-step library.
Above it the support parameter L need not equal the finite modulus length. -/
def Block (ξ u : ℝ) : Prop :=
  ThreeStep.Block (1/7) u ∨
    ∃ x b z r L t l g p a k S T d e X Y H D : ℝ,
    x ≤ ξ ∧ 1 ≤ 7*x ∧ 0 ≤ z ∧ z ≤ r ∧ r+2*t ≤ L ∧
    0 ≤ t ∧ 0 ≤ p ∧ 0 ≤ g ∧ 0 ≤ l ∧ a=2*b-z ∧
    (g+l+p ≤ b ∧ z ≤ 2*b ∧ z ≤ 2*(g+l+p)) ∧ Cap x L t k ∧
    (let c := saving ξ;
      (2*u ≤ 2*x-2*b+z-l-k ∧ 2*x+z+2*c ≤ 2*b+l+k) ∨
      (2*b+l+k ≤ 2*x+z+2*c ∧
        (((2*x ≤ k) ∧ Coarse x b z r L l k u) ∨
         (4 ≤ 5*L ∧ 4 ≤ 15*(L-2*t) ∧ Coarse x b z r L l k u) ∨
         Coarse x b z r L l (2*x) u ∨
          ((5*e ≤ 5*(-3+3*x+b+L-2*t-g)-2*r+2*z ∧ 3*e ≤ 3*(-3+3*x+b+L-g)-L) ∧
           Joint x b p l g S u ∧ Original x b z r L l p k S d e u ∧
           Edges r x b p a l k S T d e X Y u ∧ Walk x b a l r z p T d X Y H D))))

theorem block_bound (ξ u : ℝ) (hl : 1/7 ≤ ξ) (hh : ξ < 9/58) (data : Block ξ u) :
    u ≤ -saving ξ := by
  rcases data with prev | ⟨x,b,z,r,L,t,l,g,p,a,k,S,T,d,e,X,Y,H,D,hx,lo,hz,hr,hL,ht,
    hp,hg,he,ha,mask,cap,br⟩
  · exact (ThreeStep.block_bound _ _ le_rfl (by norm_num) prev).trans
      (neg_le_neg (band ξ hl hh).2.1.le)
  have q := exponent x ξ (saving ξ) hx (by linarith) (by unfold saving; ring) lo
  exact lp x b z r L t l g p a k S T d e X Y u (saving ξ) H D
    q.2.1 lo q.1 hz hr hL ht hp hg he ha mask cap br

/-- A is the signed average in both half-differences, with the mask
index included in i. The absolute value is taken after averaging. -/
theorem signedDeletion {ι : Type*} (s : Finset ι) (ξ Q : ℝ) (w u : ι → ℝ)
    (A : ι → ℂ) (hl : 1/7 ≤ ξ) (hh : ξ < 9/58) (hQ : 1 ≤ Q)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ha : ∀ i ∈ s, ‖A i‖ ≤ w i * Q ^ (u i))
    (hb : ∀ i ∈ s, Block ξ (u i)) :
    (∑ i ∈ s, ‖A i‖) ≤ (∑ i ∈ s, w i) * Q ^ (-saving ξ) := by
  rw [sum_mul]
  exact sum_le_sum fun i hi => (ha i hi).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ
      (block_bound ξ (u i) hl hh (hb i hi))) (hw i hi))

theorem intermediate :
    (3/20:ℝ) < 5/33 ∧ 5/33 < (9/58:ℝ) ∧
    2*(1+(5/33:ℝ)) = 76/33 ∧ 0 < saving (5/33) ∧
    saving (31/200) = 1/10^10 := by norm_num [saving]

theorem typeII (ξ h r j : ℝ) (h0 : 0 < h) (hi : ξ < 9/58)
    (hj : j ≤ 2*ξ*h) (hw : 3/16*(4*h) ≤ r ∧ r ≤ 61/200*(4*h)) :
    3*h/4 ≤ r ∧ (4-18/29-61/50)*h < 4*h-2*j-r ∧
    h < 4*h-2*j-r ∧ h+r+2*j < 4*h := by
  have e := mul_lt_mul_of_pos_right hi h0
  refine ⟨by linarith [hw.1], ?_, ?_, ?_⟩ <;> linarith [hw.2]

/-- At D=1: the short range is supplied by the older phase estimate.
The second branch is the normalized quadratic window after summing depths. -/
def Geometry (s K : ℝ) : Prop :=
  (s ≤ 3/2 ∧ Top s K 0) ∨ (3/2 ≤ s ∧
    (∃ j : ℝ, 0 ≤ j ∧ 2*K ≤ 3*s-6-j) ∨ 3/2 ≤ s ∧ 2*K ≤ 2*s-4)

theorem top_saving (s K u : ℝ) (hs : 1 ≤ s) (hh : s < 2)
    (geom : Geometry s K) (mix : 4*u ≤ 2*(s-3) ∨ 4*u ≤ 2*K+s-2) :
    u ≤ -(3*(2-s)/4) ∧ u < 0 := by
  have h : K ≤ s-2 := by
    rcases geom with ⟨low,h⟩ | (⟨_,j,hj,h⟩ | ⟨_,h⟩)
    · unfold Top at h
      rcases h with ⟨_,h⟩ | ⟨_,h|h⟩ <;> linarith
    all_goals linarith
  have r := CartierWindow.pure s K u hs h mix
  constructor <;> linarith

def MaskPair (s K w u : ℝ) : Prop :=
  ∃ b j k z l r q₂ : ℝ, 0 ≤ b ∧ 0 ≤ l ∧ z ≤ w ∧ r ≤ 2*k ∧ b ≤ j+k ∧
   (2*u ≤ s+w-3 ∨ 2*u ≤ K-1-2*b+z ∨
      (2 ≤ s+4*b ∧ 2*u ≤ K+z-2*b-l) ∨
      (q₂ ≤ -4*j-2+2*l-6*k+s+r+2*w ∧ 4*u ≤ 4*b+q₂+2*(K-l)))

theorem pair (s K w u : ℝ) (hs : 1 ≤ s) (p : MaskPair s K w u) :
    4*u ≤ 2*(s+w-3) ∨ 4*u ≤ 2*K+2*w+s-2 := by
  obtain ⟨b,j,k,z,l,r,q,hb,hl,hz,hr,hjk,h⟩ := p
  exact top_mixed s K w b j k z l r q u hs hb hl hz hr hjk h

theorem pureTop {ι : Type*} (I : Finset ι) (s Q : ℝ) (K w u : ι → ℝ)
    (A : ι → ℂ) (hs : 1 ≤ s) (hh : s < 2) (hQ : 1 ≤ Q)
    (hw : ∀ i ∈ I, 0 ≤ w i) (ha : ∀ i ∈ I, ‖A i‖ ≤ w i * Q ^ (u i))
    (hg : ∀ i ∈ I, Geometry s (K i)) (hp : ∀ i ∈ I, MaskPair s (K i) 0 (u i)) :
    (∑ i ∈ I, ‖A i‖) ≤ (∑ i ∈ I, w i) * Q ^ (-(3*(2-s)/4)) := by
  rw [sum_mul]
  refine sum_le_sum fun i hi => (ha i hi).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ ?_) (hw i hi))
  exact (top_saving s _ _ hs hh (hg i hi) (by simpa using pair _ _ _ _ hs (hp i hi))).1

theorem mixedTop (s i K w u : ℝ) (hs : 1 ≤ s) (hw : 0 ≤ w) (total : s=i+w)
    (geom : (1 ≤ i ∧ K ≤ i-2+3*w ∧ s+2*w < 2) ∨
            (i ≤ 1 ∧ K ≤ -i+3*w ∧ 10*w < s+2 ∧ s+w < 2))
    (hp : MaskPair s K w u) : u < 0 := by
  have a := pair _ _ _ _ hs hp
  rcases geom with ⟨_,h,_⟩ | ⟨_,_,_,_⟩
  · rcases CartierWindow.mixed _ _ _ _ _ total h a with b|b <;> linarith
  · rcases a with b|b <;> linarith

end
end AffineShiftedStrip.CartierDeletion
