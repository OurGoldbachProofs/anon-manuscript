import AffineShiftedStrip.CartierDeletion.JointMasks

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 10000000

namespace AffineShiftedStrip.CartierDeletion
open Std Lean.Grind
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- Two estimates on one bucket. T is the translated log mass.
    The unshifted graph is the case a=0 and T=S. -/
def Edges (r x b p a l k S T d e X Y u : R) : Prop :=
  S+a ≤ T ∧ d=2*(b-p+S-u)+e ∧ 2*u ≤ 2*(b-p)+S+2*x-l-k ∧
  X ≤ Y ∧ 2*(T-d-X-Y) ≤ 4*x+4*l+2*a+r

def Regular (x b z r L t l g p k c : R) : Prop :=
  1 ≤ 7*x ∧ 58*x+100000000*c ≤ 9 ∧ 0 < c ∧
  0 ≤ z ∧ z ≤ r ∧ r+2*t ≤ L ∧ 0 ≤ t ∧
  0 ≤ g ∧ 0 ≤ p ∧ 0 ≤ l ∧ g+l+p ≤ b ∧ z ≤ 2*b ∧ z ≤ 2*(g+l+p) ∧
  2*b+l+k ≤ 2*x+z+2*c ∧ Cap x L t k

/-- The column exponent is the larger of the two vertex exponents. -/
theorem first_long (x b z r L t l g p a k S T d e X Y u c : R)
    (data : Regular x b z r L t l g p k c)
    (edges : Edges r x b p a l k S T d e X Y u)
    (sz : (5*e ≤ 5*(-3+3*x+b+L-2*t-g)-2*r+2*z ∧ 3*e ≤ 3*(-3+3*x+b+L-g)-L))
    (mask : Joint x b p l g S u)
    (long : 2*T ≤ -4*b-2*l+4*x+2*a-Y) : u ≤ -c := by
  unfold Regular Cap at data
  unfold Edges at edges
  unfold Joint at mask
  grind

/-- If a short bucket is potentially large, H is its allowable loss
    compared with the unrestricted size estimate. D is log column degree. -/
def Budget (x b z r L t l g p a k S T d e X Y u c H D : R) : Prop :=
  Regular x b z r L t l g p k c ∧ Edges r x b p a l k S T d e X Y u ∧
  a=2*b-z ∧ (5*e ≤ 5*(-3+3*x+b+L-2*t-g)-2*r+2*z ∧ 3*e ≤ 3*(-3+3*x+b+L-g)-L) ∧
  H=2*(1+x+a)+d-4*b-2*l-3*T ∧ 0 ≤ H ∧ D=T-d-Y ∧ -c ≤ u

theorem ranges (x b z r L t l g p a k S T d e X Y u c H D : R)
    (h : Budget x b z r L t l g p a k S T d e X Y u c H D) :
    D+H+2*l < 2 := by
  unfold Budget Regular Cap Edges at h
  grind

theorem both_short (x b z r L t l g p a k S T d e X Y u c H D : R)
    (h : Budget x b z r L t l g p a k S T d e X Y u c H D)
    (orig : 12*u ≤ 15*x-1-2*b-z+2*r-6*k-L-2*l)
    (walk : 5*T ≤ -6*b-4*l+2*(2*(1+x+a)+d)) : u ≤ -c := by
  unfold Budget Regular Cap Edges at h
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
  unfold Budget Regular Cap Edges at h
  unfold Continue at active
  grind

theorem multiple_lifts (x b z r L t l g p a k S T d e X Y u c H D t' f w : R)
    (h : Budget x b z r L t l g p a k S T d e X Y u c H D)
    (active : Continue r z l p X H D t' f w)
    (walk : 10*T ≤ 2*(-6*b-4*l+2*(1+x+a)+d-w+T-X+2*(t'+1+x+a)-4+D-f-(1+x+a))+t') :
    u ≤ -c := by
  unfold Budget Regular Cap Edges at h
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
    (ha : a=2*b-z) (sz : (5*e ≤ 5*(-3+3*x+b+L-2*t-g)-2*r+2*z ∧ 3*e ≤ 3*(-3+3*x+b+L-g)-L))
    (orig : 12*u ≤ 15*x-1-2*b-z+2*r-6*k-L-2*l)
    (mask : Joint x b p l g S u)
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

end AffineShiftedStrip.CartierDeletion
