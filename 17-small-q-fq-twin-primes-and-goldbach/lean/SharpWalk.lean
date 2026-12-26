import Quarter

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 10000000

namespace SharpWalk
open TernarySignedDeletion
open Std Lean.Grind
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def Size (x b z r L t g S e : R) : Prop :=
  S ≤ z-4*b ∧ 2*e ≤ 2*(-3+3*x+b+L-2*t-g)-r+z ∧
  3*e ≤ 3*(-3+3*x+b+L-g)-L ∧
  ((L ≤ 4*x ∧ 2*e ≤ 2*(-3+3*x+b+L-g)-L) ∨
    (4*x ≤ L ∧ e ≤ -3+3*x+b+L-g-2*x))

def Extra (x b p l g L t z S u c : R) : Prop :=
  (2*u ≤ 2*(b-p)+S+2*x-l-(b-g-l-p) ∧ 2*b+l+(b-g-l-p) ≤ 2*x+z+2*c) ∨
  (4*u ≤ 2*(2*(b-p)+S-l)+9*x-1+(b-g-l-p)-L+2*t ∧
   2*(2*b+l)+1-5*x-(b-g-l-p)+L-2*t ≤ 2*(2*x+z+2*c))

theorem extra (x b p l g L t z S u c y : R)
    (pair : 2*u ≤ 2*(b-p)+S+y-l)
    (m : y ≤ 2*x-(b-g-l-p) ∨ 2*y ≤ 9*x-1+(b-g-l-p)-L+2*t)
    (energy : S ≤ z-4*b) (hp : 0 ≤ p) (large : -c ≤ u) :
    Extra x b p l g L t z S u c := by
  unfold Extra
  grind

/-- Two estimates on one bucket. T is the translated log mass.
    The unshifted graph is the case a=0 and T=S. -/
def Edges (r x b p a l k S T d e X Y u : R) : Prop :=
  S+a ≤ T ∧ d=2*(b-p+S-u)+e ∧ 2*u ≤ 2*(b-p)+S+2*x-l-k ∧
  X ≤ Y ∧ 2*(T-d-X-Y) ≤ 4*x+4*l+2*a+r

def Regular (x b z r L t l g p k c : R) : Prop :=
  1 ≤ 7*x ∧ 51*x+100000000*c ≤ 8 ∧ 0 < c ∧
  0 ≤ z ∧ z ≤ r ∧ r+2*t ≤ L ∧ 0 ≤ t ∧
  0 ≤ g ∧ 0 ≤ p ∧ 0 ≤ l ∧ g+l+p ≤ b ∧ z ≤ 2*b ∧ z ≤ 2*(g+l+p) ∧
  2*b+l+k ≤ 2*x+z+2*c ∧ Cap x L t k

/-- The column exponent is the larger of the two vertex exponents. -/
theorem first_long (x b z r L t l g p a k S T d e X Y u c : R)
    (data : Regular x b z r L t l g p k c)
    (edges : Edges r x b p a l k S T d e X Y u)
    (sz : (Size x b z r L t g S e))
    (mask : Extra x b p l g L t z S u c)
    (long : 2*T ≤ -4*b-2*l+4*x+2*a-Y) : u ≤ -c := by
  unfold Regular Cap at data
  unfold Edges at edges
  unfold Extra at mask
  unfold Size at sz
  grind

/-- If a short bucket is potentially large, H is its allowable loss
    compared with the unrestricted size estimate. D is log column degree. -/
def Budget (x b z r L t l g p a k S T d e X Y u c H D : R) : Prop :=
  Regular x b z r L t l g p k c ∧ Edges r x b p a l k S T d e X Y u ∧
  a=2*b-z ∧ (Size x b z r L t g S e) ∧
  H=2*(1+x+a)+d-4*b-2*l-3*T ∧ 0 ≤ H ∧ D=T-d-Y ∧ -c ≤ u

theorem ranges (x b z r L t l g p a k S T d e X Y u c H D : R)
    (h : Budget x b z r L t l g p a k S T d e X Y u c H D) :
    D+H+2*l < 2 := by
  unfold Budget Regular Cap Edges Size at h
  grind

theorem both_short (x b z r L t l g p a k S T d e X Y u c H D : R)
    (h : Budget x b z r L t l g p a k S T d e X Y u c H D)
    (orig : 12*u ≤ 15*x-1-2*b-z+2*r-6*k-L-2*l)
    (walk : 5*T ≤ -6*b-4*l+2*(2*(1+x+a)+d)) : u ≤ -c := by
  unfold Budget Regular Cap Edges Size at h
  grind

/-- t' is the intermediate length. f is the largest log multiplicity
    of a subrecord of length at least the cutoff at a fixed column. -/
def Continue (r z l p X H D t' f w : R) : Prop :=
  0 ≤ w ∧ w ≤ H ∧ 0 ≤ f ∧ f ≤ D ∧ t' ≤ f+w ∧ t' ≤ X+r-z+2*l+2*p+w

theorem unique_lift (x b z r L t l g p a k S T d e X Y u c H D t' f w : R)
    (h : Budget x b z r L t l g p a k S T d e X Y u c H D)
    (active : Continue r z l p X H D t' f w)
    (walk : 5*T ≤ -6*b-4*l+2*(1+x+a)+d-w+T-X+t'+(1+x+a)-2+D-f) :
    u ≤ -c := by
  unfold Budget Regular Cap Edges Size at h
  unfold Continue at active
  grind

theorem multiple_lifts (x b z r L t l g p a k S T d e X Y u c H D t' f w : R)
    (h : Budget x b z r L t l g p a k S T d e X Y u c H D)
    (active : Continue r z l p X H D t' f w)
    (walk : 10*T ≤ 2*(-6*b-4*l+2*(1+x+a)+d-w+T-X+2*(t'+1+x+a)-4+D-f-(1+x+a))+t') :
    u ≤ -c := by
  unfold Budget Regular Cap Edges Size at h
  unfold Continue at active
  grind

/-- w is the deficit of the first pair estimate, initially using the
    degree bound. When the range tests pass, it includes both refinements. -/
def Walk (x b a l r z p T d X Y H D : R) : Prop :=
  2*T ≤ -4*b-2*l+4*x+2*a-Y ∨
  (H=2*(1+x+a)+d-4*b-2*l-3*T ∧ 0 ≤ H ∧ D=T-d-Y ∧
    (D+H+2*l < 2 →
    ∃ t' f w, 0 ≤ w ∧ (H < w ∨ (w ≤ H ∧ t' ≤ X+r-z+2*l+2*p+w ∧ t' ≤ f+w ∧
      0 ≤ f ∧ f ≤ D)) ∧
      ((H < w ∧ 3*T ≤ -4*b-2*l+2*(1+x+a)+d-w) ∨
       (w ≤ H ∧ (5*T ≤ -6*b-4*l+2*(2*(1+x+a)+d)-w ∨
        5*T ≤ -6*b-4*l+2*(1+x+a)+d-w+T-X+t'+(1+x+a)-2+D-f ∨
        10*T ≤ 2*(-6*b-4*l+2*(1+x+a)+d-w+T-X+2*(t'+1+x+a)-4+D-f-(1+x+a))+t')))))

theorem walk_bound (x b z r L t l g p a k S T d e X Y u c H D : R)
    (data : Regular x b z r L t l g p k c)
    (edges : Edges r x b p a l k S T d e X Y u)
    (ha : a=2*b-z) (sz : (Size x b z r L t g S e))
    (orig : 12*u ≤ 15*x-1-2*b-z+2*r-6*k-L-2*l)
    (mask : Extra x b p l g L t z S u c)
    (path : Walk x b a l r z p T d X Y H D) : u ≤ -c := by
  rcases path with long | ⟨hh,h0,hd,next⟩
  · exact first_long x b z r L t l g p a k S T d e X Y u c data edges sz mask long
  by_cases hu : -c ≤ u
  · have h : Budget x b z r L t l g p a k S T d e X Y u c H D :=
      ⟨data,edges,ha,sz,hh,h0,hd,hu⟩
    have hr := ranges x b z r L t l g p a k S T d e X Y u c H D h
    obtain ⟨v,f,w,hw,active,stop⟩ := next hr
    rcases stop with ⟨ht,halt⟩ | ⟨ht,walk⟩
    · grind
    have cont : Continue r z l p X H D v f w := by unfold Continue; grind
    rcases walk with short | uni | multi
    · exact both_short x b z r L t l g p a k S T d e X Y u c H D h orig (by grind)
    · exact unique_lift x b z r L t l g p a k S T d e X Y u c H D v f w h cont uni
    · exact multiple_lifts x b z r L t l g p a k S T d e X Y u c H D v f w h cont multi
  · grind

theorem balanced (a r s h t : Nat) (hm : h ≤ r+s) (hl : t ≤ h) :
    t ≤ a+2*(r+s-a) := by
  omega

theorem balanced_window (r j h : Nat) (hr : 50*r ≤ 61*h)
    (hj : 51*j ≤ 16*h) (hh : 0 < h) : h + r + 2*j < 4*h := by
  omega

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem large_masks (x b c : R) (hx : 51*x+100000000*c ≤ 8) (hc : 0 < c)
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
    (hx : 51*x+100000000*c ≤ 8) (hx0 : 1 ≤ 7*x) (hc : 0 < c)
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
          ((Size x b z r L t g S e) ∧ Extra x b p l g L t z S u c ∧ Original x b z r L l p k S d e u ∧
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

theorem exponent (x ξ c : R) (hx : x ≤ ξ) (endpt : 51*ξ < 8)
    (margin : 100000000*c = 8-51*ξ) (low : 1 ≤ 7*x) :
    0 < c ∧ 51*x+100000000*c ≤ 8 ∧ 7000000*c < 1 ∧
      51*(2+2*x)+200000000*c ≤ 118 := by
  grind


theorem prior_test : (-(17:Rat)/29 + 4*(9/58) = 1/29) ∧
    -(17:Rat)/29 > -4*(9/58) ∧ (1-5*(9:Rat)/58-9/58)/2=1/29 := by
  decide +kernel

theorem boundary : ∃ x b S e d X T : Rat,
    51*x=8 ∧ 51*b=7 ∧ S+2*b+2*x=(1-5*x-b)/2 ∧ S= -4*b ∧
    e= -3+3*x+b ∧ d=2*(b+S)+e ∧ T=S+2*b ∧
    S-d=2*X+2*x ∧ T-d=2*X+2*x+2*b ∧
    2*S= -4*b+4*x-X ∧ 2*T= -4*b+4*x+4*b-X ∧
    2+2*x=118/51 ∧ x-9/58=5/2958 := by
  exact ⟨8/51,7/51,-28/51,-122/51,-164/51,20/17,-14/51,by decide +kernel⟩

theorem higher (j r h : Nat) (hj : 51*j < 16*h)
    (hr : 51*r ≤ 121*h) : h+r+2*j < 4*h := by omega

end SharpWalk
