import AffineShiftedStrip.ThreeStep.Walk
import AffineShiftedStrip.ThreeStep.PathEnergy
import AffineShiftedStrip.ThreeStep.TopDigits
import AffineShiftedStrip.ThreeStep.PrimeMoments

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000

namespace AffineShiftedStrip.ThreeStep
open Std Lean.Grind

theorem balanced (a r s h t : Nat) (hm : h ≤ r+s) (hl : t ≤ h) :
    t ≤ a+2*(r+s-a) := by
  omega

theorem balanced_window (r j h : Nat) (hr : 50*r ≤ 61*h)
    (hj : 10*j ≤ 3*h) (hh : 0 < h) : h + r + 2*j < 4*h := by
  omega

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem large_masks (x b c : R) (hx : 20*x+1000000*c ≤ 3) (hc : 0 < c)
    (hb : 3 ≤ 4*b) : 2+2*x-4*b ≤ -2*c ∧ 2*x-1 ≤ -2*c ∧ 4*x+3 ≤ 4 := by
  grind

def Coarse (x b z r L l k u : R) : Prop :=
  6*u ≤ 10*x-1-3*k ∨ 12*u ≤ 15*x-1-2*b-z+2*r-6*k-L-2*l

theorem early_exit (x b z r L t l g p k c u : R)
    (data : Regular x b z r L t l g p k c)
    (exit : ((2*x ≤ k ∨ 2*x ≤ r) ∧ Coarse x b z r L l k u) ∨
      (5 ≤ 12*L ∧ 1 ≤ 8*(L-2*t) ∧ Coarse x b z r L l k u) ∨
      Coarse x b z r L l (2*x) u) :
    u ≤ -c := by
  unfold Regular Cap at data
  unfold Coarse at exit
  grind

/-- The coarse test is applied to the original graph, independently of
    the three-step argument on its translates. -/
def Original (x b z r L l p k S d e u : R) : Prop :=
  (12*u ≤ 15*x-1-2*b-z+2*r-6*k-L-2*l) ∨
  (∃ X Y, Edges x b p 0 l k S S d e X Y u ∧ 2*S ≤ -4*b-2*l+4*x-Y)

/-- This is the full exponent elimination, with the analytic estimates
    as hypotheses. The actual sums and asymptotic factors are external. -/
theorem lp (x b z r L t l g p a k S T d e X Y u c H D : R)
    (hx : 20*x+1000000*c ≤ 3) (hx0 : 1 ≤ 8*x) (hc : 0 < c)
    (hz : 0 ≤ z) (hr : z ≤ r) (hL : r+2*t ≤ L)
    (ht : 0 ≤ t) (hp : 0 ≤ p) (hg : 0 ≤ g) (hl : 0 ≤ l)
    (ha : a=2*b-z) (mask : g+l+p ≤ b ∧ z ≤ 2*b ∧ z ≤ 2*(g+l+p))
    (cap : Cap L t k)
    (branch :
      (2*u ≤ 2*x-2*b+z-l-k ∧ 2*x+z+2*c ≤ 2*b+l+k) ∨
      (2*b+l+k ≤ 2*x+z+2*c ∧
        (((2*x ≤ k ∨ 2*x ≤ r) ∧ Coarse x b z r L l k u) ∨
         (5 ≤ 12*L ∧ 1 ≤ 8*(L-2*t) ∧ Coarse x b z r L l k u) ∨
         Coarse x b z r L l (2*x) u ∨
          (6*e ≤ 6*(-3+3*x+b+L-2*t-g)-r+z ∧ Original x b z r L l p k S d e u ∧
           Edges x b p a l k S T d e X Y u ∧ Walk x b a l r z p T d X Y H D)))) :
    u ≤ -c := by
  rcases branch with drop | ⟨keep,rest⟩
  · grind
  have data : Regular x b z r L t l g p k c :=
    ⟨hx0,hx,hc,hz,hr,hL,ht,hg,hp,hl,mask.1,mask.2.1,mask.2.2,keep,cap⟩
  have easy := early_exit x b z r L t l g p k c u data
  rcases rest with h | h | h | ⟨sz,orig,edges,path⟩
  · exact easy (.inl h)
  · exact easy (.inr (.inl h))
  · exact easy (.inr (.inr h))
  rcases orig with short | ⟨i,j,ed,long⟩
  · exact walk_bound x b z r L t l g p a k S T d e X Y u c H D data edges ha sz short path
  · exact first_long x b z r L t l g p 0 k S S d e i j u c data ed sz (by grind)

theorem exponent (x ξ c : R) (hx : x ≤ ξ) (endpt : 20*ξ < 3)
    (margin : 1000000*c = 3-20*ξ) (low : 1 ≤ 8*x) :
    0 < c ∧ 20*x+1000000*c ≤ 3 ∧ 8000*c < 1 ∧
      20*(2+2*x)+2000000*c ≤ 46 := by
  grind

/-- A closed-end witness for the relaxed inequalities, not an edge set. -/
theorem boundary : ∃ x b S T e d n N X m : Rat,
    20*x=3 ∧ b=x ∧ S+2*x+2*b=0 ∧ e= -3+3*x+b ∧ d=2*(b+S)+e ∧
    S=n+d ∧ T=N+d ∧ 2*b+2*n+d+e=0 ∧ N=n+2*b ∧
    2*X+m=N ∧ m=2*x+2*b ∧ 2*T= -4*b+4*x+4*b-X ∧
    2*S= -4*b+4*x-X := by
  exact ⟨3/20,3/20,-3/5,-3/10,-12/5,-33/10,27/10,3,6/5,3/5, by decide +kernel⟩

end AffineShiftedStrip.ThreeStep
