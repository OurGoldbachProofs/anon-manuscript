import AffineShiftedStrip.CartierDeletion.QuarticDepth
import AffineShiftedStrip.CartierDeletion.CartierWindow
import AffineShiftedStrip.CartierDeletion.EulerWindow
import AffineShiftedStrip.CartierDeletion.Walk
import AffineShiftedStrip.CartierDeletion.PathEnergy
import AffineShiftedStrip.CartierDeletion.StationarySystem
import AffineShiftedStrip.CartierDeletion.ConvolutionTest

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000

namespace AffineShiftedStrip.CartierDeletion
open Std Lean.Grind

theorem balanced (a r s h t : Nat) (hm : h ≤ r+s) (hl : t ≤ h) :
    t ≤ a+2*(r+s-a) := by
  omega

theorem balanced_window (r j h : Nat) (hr : 50*r ≤ 61*h)
    (hj : 58*j ≤ 18*h) (hh : 0 < h) : h + r + 2*j < 4*h := by
  omega

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem large_masks (x b c : R) (hx : 58*x+100000000*c ≤ 9) (hc : 0 < c)
    (hb : 3 ≤ 4*b) : 2+2*x-4*b ≤ -2*c ∧ 2*x-1 ≤ -2*c ∧ 4*x+3 ≤ 4 := by
  grind

def Coarse (x b z r L l k u : R) : Prop :=
  6*u ≤ 10*x-1-3*k ∨ 12*u ≤ 15*x-1-2*b-z+2*r-6*k-L-2*l

theorem early_exit (x b z r L t l g p k c u : R)
    (data : Regular x b z r L t l g p k c)
    (exit : ((2*x ≤ k) ∧ Coarse x b z r L l k u) ∨
      (4 ≤ 5*L ∧ 4 ≤ 15*(L-2*t) ∧ Coarse x b z r L l k u) ∨
      Coarse x b z r L l (2*x) u) :
    u ≤ -c := by
  unfold Regular Cap at data
  unfold Coarse at exit
  grind

/-- The coarse test is applied to the original graph, independently of
    the three-step argument on its translates. -/
def Original (x b z r L l p k S d e u : R) : Prop :=
  (12*u ≤ 15*x-1-2*b-z+2*r-6*k-L-2*l) ∨
  (∃ X Y, Edges r x b p 0 l k S S d e X Y u ∧ 2*S ≤ -4*b-2*l+4*x-Y)

/-- This is the full exponent elimination, with the analytic estimates
    as hypotheses. The actual sums and asymptotic factors are external. -/
theorem lp (x b z r L t l g p a k S T d e X Y u c H D : R)
    (hx : 58*x+100000000*c ≤ 9) (hx0 : 1 ≤ 7*x) (hc : 0 < c)
    (hz : 0 ≤ z) (hr : z ≤ r) (hL : r+2*t ≤ L)
    (ht : 0 ≤ t) (hp : 0 ≤ p) (hg : 0 ≤ g) (hl : 0 ≤ l)
    (ha : a=2*b-z) (mask : g+l+p ≤ b ∧ z ≤ 2*b ∧ z ≤ 2*(g+l+p))
    (cap : Cap x L t k)
    (branch :
      (2*u ≤ 2*x-2*b+z-l-k ∧ 2*x+z+2*c ≤ 2*b+l+k) ∨
      (2*b+l+k ≤ 2*x+z+2*c ∧
        (((2*x ≤ k) ∧ Coarse x b z r L l k u) ∨
         (4 ≤ 5*L ∧ 4 ≤ 15*(L-2*t) ∧ Coarse x b z r L l k u) ∨
         Coarse x b z r L l (2*x) u ∨
          ((5*e ≤ 5*(-3+3*x+b+L-2*t-g)-2*r+2*z ∧ 3*e ≤ 3*(-3+3*x+b+L-g)-L) ∧ Joint x b p l g S u ∧ Original x b z r L l p k S d e u ∧
           Edges r x b p a l k S T d e X Y u ∧ Walk x b a l r z p T d X Y H D)))) :
    u ≤ -c := by
  rcases branch with drop | ⟨keep,rest⟩
  · grind
  have data : Regular x b z r L t l g p k c :=
    ⟨hx0,hx,hc,hz,hr,hL,ht,hg,hp,hl,mask.1,mask.2.1,mask.2.2,keep,cap⟩
  have easy := early_exit x b z r L t l g p k c u data
  rcases rest with h | h | h | ⟨sz,joint,orig,edges,path⟩
  · exact easy (.inl h)
  · exact easy (.inr (.inl h))
  · exact easy (.inr (.inr h))
  rcases orig with short | ⟨i,j,ed,long⟩
  · exact walk_bound x b z r L t l g p a k S T d e X Y u c H D data edges ha sz short joint path
  · exact first_long x b z r L t l g p 0 k S S d e i j u c data ed sz joint (by grind)

theorem exponent (x ξ c : R) (hx : x ≤ ξ) (endpt : 58*ξ < 9)
    (margin : 100000000*c = 9-58*ξ) (low : 1 ≤ 7*x) :
    0 < c ∧ 58*x+100000000*c ≤ 9 ∧ 7000000*c < 1 ∧
      58*(2+2*x)+200000000*c ≤ 134 := by
  grind

/-- The former equality configuration violates the joint mask estimate. -/
theorem removed (x b S : R) (hx : 20*x=3) (hb : b=x) (hS : 5*S= -3) :
    ¬ Joint x b 0 0 0 S 0 := by
  unfold Joint
  grind

theorem removed_short (x L e : R) (hx : 33*x=5) (hL : 11*L=2) (he : 11*e= -26) :
    ¬ 3*e ≤ 3*(-3+3*x+L)-L := by
  grind

/-- The two graphs put the same obstruction at the new endpoint. -/
theorem boundary : ∃ x b S e d X T : Rat,
    58*x=9 ∧ b=x ∧ S+2*b+2*x=(1-5*x-b)/2 ∧
    e= -3+3*x+b ∧ d=2*(b+S)+e ∧ T=S+2*b ∧
    S-d=2*X+2*x ∧ T-d=2*X+2*x+2*b ∧
    2*S= -4*b+4*x-X ∧ 2*T= -4*b+4*x+4*b-X ∧
    2+2*x=67/29 := by
  exact ⟨9/58,9/58,-17/29,-69/29,-94/29,34/29,-8/29,by decide +kernel⟩

end AffineShiftedStrip.CartierDeletion
