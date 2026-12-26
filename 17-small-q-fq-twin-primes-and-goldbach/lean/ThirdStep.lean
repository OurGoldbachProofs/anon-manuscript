import DepthRefinement

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 50000000

namespace ThirdStep
open Std Lean.Grind FiberWalk FiberGain

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem lifts (s x a r v c : R) (length : s=1+x+a)
    (dep : v+2*(a+r) ≤ 2*s+c) (long : 2 ≤ v) :
    2*s-v ≤ 2*x+2*a ∧ 2*s-v+(2*v-4-c) ≤ 4*x+2*a-2*r := by grind

theorem zero_mode (T d X Y x a l r N m U V : R)
    (num : N=T-d) (cell : 2*m ≤ 4*x+4*l+2*a+r)
    (left : U ≤ 2*N-X-Y) (right : 2*V ≤ X+Y+2*m) :
    3*d+2*U+2*V-2-2*l ≤ 3*d+4*(T-d)-X-Y+4*x+4*l+2*a+r-2-2*l := by grind

theorem nonzero_mode (T d x Y a L N U V : R)
    (num : N=T-d) (pairs : U ≤ 2*N-Y+L) (last : V ≤ 1+x+a) :
    3*d+U+2*V ≤ 3*d+2*(T-d)-Y+L+2*(1+x+a) := by grind

theorem short_mode (T d x a b l N U V : R)
    (num : N=T-d) (pairs : U ≤ N+2*(1+x+a)) (last : V ≤ 1+x+a)
    (six : 6*T ≤ -6*b-4*l+3*d+U+2*V) :
    5*T ≤ -6*b-4*l+2*(2*(1+x+a)+d) := by grind

def Bounds (x b z r L t g S e : R) : Prop :=
  S ≤ z-4*b ∧ 2*e ≤ 2*(-3+3*x+b+L-2*t-g)-r+z ∧
  3*e ≤ 3*(-3+3*x+b+L-g)-L ∧
  ((L+t ≤ 4*x ∧ 2*e ≤ 2*(-3+3*x+b+L-g)-L-t) ∨
    (4*x ≤ L+t ∧ e ≤ -3+3*x+b+L-g-2*x))

def DataSet (x b z r L t l g p k c : R) : Prop :=
  1 ≤ 7*x ∧ 6*x+1000000*c ≤ 1 ∧ 0 < c ∧
  0 ≤ z ∧ z ≤ r ∧ r+2*t ≤ L ∧ L ≤ 1+x ∧ 0 ≤ t ∧
  0 ≤ g ∧ 0 ≤ p ∧ 0 ≤ l ∧ g+l+p ≤ b ∧ z ≤ 2*b ∧ z ≤ 2*(g+l+p) ∧
  2*b+l+k ≤ 2*x+z+2*c ∧ Cap x L t k

def Exit (x b z r L t l k u : R) : Prop :=
  (2*x ≤ k ∧ Coarse x b z r L l k u) ∨
  (5 ≤ 6*L ∧ 5 ≤ 18*(L-2*t) ∧ Coarse x b z r L l k u) ∨
  Coarse x b z r L l (2*x) u

theorem early (x b z r L t l g p k c u : R)
    (data : DataSet x b z r L t l g p k c)
    (stop : Exit x b z r L t l k u) : u ≤ -c := by
  unfold DataSet Cap at data
  unfold Exit Coarse at stop
  grind

def Terminal (x a b l r T d X Y : R) : Prop :=
  let N := T-d
  let D := 6*T+6*b+4*l-3*d
  D ≤ 4*N-X-Y+4*x+4*l+2*a+r-2-2*l ∨
    (2*T ≤ -4*b-2*l+4*x+2*a-Y ∧
      (D ≤ 2*N-Y+4*x+2*a-2*r+2*(1+x+a) ∨ D ≤ 2*N-Y+2*x+2*a+2*(1+x+a)))

theorem terminal (x b z r L t l g p a k S T d e X Y u c : R)
    (data : DataSet x b z r L t l g p k c)
    (edges : Edges r x b p a l k S T d e X Y u)
    (sz : Bounds x b z r L t g S e)
    (mask : Extra x b p l g L t z S u c)
    (halt : Terminal x a b l r T d X Y) : u ≤ -c := by
  unfold DataSet Cap at data
  unfold Edges at edges
  unfold Extra at mask
  unfold Bounds at sz
  unfold Terminal at halt
  grind (splits := 50)

theorem both (x b z r L t l g p a k S T d e X Y u c : R)
    (data : DataSet x b z r L t l g p k c)
    (edges : Edges r x b p a l k S T d e X Y u)
    (sz : Bounds x b z r L t g S e)
    (mask : Extra x b p l g L t z S u c)
    (ha : a=2*b-z)
    (orig : 12*u ≤ 15*x-1-2*b-z+2*r-6*k-L-2*l)
    (walk : 5*T ≤ -6*b-4*l+2*(2*(1+x+a)+d)) : u ≤ -c := by
  unfold DataSet Cap at data
  unfold Edges at edges
  unfold Extra at mask
  unfold Bounds at sz
  grind (splits := 50)

theorem lp (x b z r L t l g p k S d e u c : R)
    (data : DataSet x b z r L t l g p k c)
    (paths : Exit x b z r L t l k u ∨
      (Bounds x b z r L t g S e ∧ Extra x b p l g L t z S u c ∧
        ((∃ X Y, Edges r x b p 0 l k S S d e X Y u ∧ Terminal x 0 b l r S d X Y) ∨
          (12*u ≤ 15*x-1-2*b-z+2*r-6*k-L-2*l ∧
            ∃ T X Y a, a=2*b-z ∧ Edges r x b p a l k S T d e X Y u ∧
             (Terminal x a b l r T d X Y ∨ 5*T ≤ -6*b-4*l+2*(2*(1+x+a)+d)))))) :
    u ≤ -c := by
  rcases paths with stop | ⟨sz,extra,orig⟩
  · exact early x b z r L t l g p k c u data stop
  rcases orig with ⟨X,Y,ed,last⟩ | ⟨coarse,T,X,Y,a,ha,ed,path⟩
  · exact terminal x b z r L t l g p 0 k S S d e X Y u c data ed sz extra last
  rcases path with last | short
  · exact terminal x b z r L t l g p a k S T d e X Y u c data ed sz extra last
  exact both x b z r L t l g p a k S T d e X Y u c data ed sz extra ha coarse short

theorem boundary : ∃ x S e d X : Rat,
    6*x=1 ∧ e= -3+3*x ∧ d=2*S+e ∧ S= -2*x ∧ S-d=2*X+2*x ∧
    6*S-3*d=4*(S-d)-2*X+4*x-2 ∧ 5*S=2*(2*(1+x)+d) ∧
    2*S < 4*x-X ∧ 2+2*x=7/3 := by
  exact ⟨1/6,-1/3,-5/2,-19/6,5/4,by decide +kernel⟩

end ThirdStep
