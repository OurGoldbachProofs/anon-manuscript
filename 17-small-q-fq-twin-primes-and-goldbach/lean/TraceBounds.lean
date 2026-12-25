import LocalDepth

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000

namespace TernarySignedDeletion
open Std Lean.Grind

/-- The number of possible conductor digits at a prime where the first
    label is fixed. The free digits are in the intersection of the second
    label and the difference. -/
theorem projection_place (a b t : Nat) (h : max a b = max a t)
    (k : max a b = max b t) : min b t + (max a b - a) + a = t + b := by
  omega

theorem lost_divisor (a b t c : Nat) (h : c ≤ b)
    (k : max a b = max a t) (k' : max a b = max b t) :
    t+c ≤ a+b+min t c := by
  omega

theorem common_place (a b t : Nat) (h : t ≤ max a b)
    (k : max a b ≤ max a t) (j : max a b ≤ max b t) :
    2*max a b ≤ a+b+t := by
  omega

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- Keep the slope of the five-axis term after the switch. -/
def Cap (x L t k : R) : Prop :=
  (L+5*x ≤ 1 ∧ k=L-t) ∨ (1 ≤ L+5*x ∧ 2*k=L-2*t+1-5*x)

theorem geometry (x L t k v : R) (range : 1 ≤ 7*x ∧ 33*x ≤ 5)
    (hk : Cap x L t k)
    (h : v ≤ 2*x-L+t ∨ 2*v ≤ 2*x-L+2*t ∨ 2*v ≤ 9*x-1-L+2*t) :
    v ≤ 2*x-k := by
  unfold Cap at hk
  grind

theorem screening (x b l z r k L t c : R)
    (hx : 33*x+10000000*c ≤ 5) (hc : 0 < c)
    (hx0 : 1 ≤ 7*x) (hl : 0 ≤ l) (hz : 0 ≤ z) (hb : z ≤ 2*b) (hr : z ≤ r)
    (hL : r + 2*t ≤ L) (ht : 0 ≤ t)
    (hk : Cap x L t k) (keep : 2*b+l+k ≤ 2*x+z+2*c) :
    r ≤ 2*k ∧ b+l ≤ 2*x+2*c ∧ b ≤ 2*x ∧
    1+x+4*b-z+2*l < 2 ∧ 2*(1+x)+2*b < 4 ∧ 2*x+l-1 ≤ -2*c := by
  unfold Cap at hk
  grind

theorem common_support (b o r i p w l : R)
    (hi : i ≤ 2*o) (hr : 2*l ≤ r)
    (hp : p = -4*(b+o)-r+2*i) (hw : w= -6*(b+o)-2*r+3*i) :
    p ≤ -4*b-2*l ∧ w ≤ -6*b-4*l := by
  grind

theorem coarse_long (x b j k o l r i rd re c S u : R)
    (hj : j+k=b+o) (hk : 0 ≤ k) (hl : 0 ≤ l)
    (hi : i ≤ 2*o) (hr : rd+re=r+i) (he : 0 ≤ re)
    (mass : 2*u ≤ 2*b+S+2*x-l-c)
    (walk : 6*S ≤ 2*(-4*(b+o)-r+2*i + 4*x-2*j+rd-1+l-3*k)+re) :
    6*u ≤ 10*x-1-3*c := by
  grind

theorem coarse_short (x b o l z r i dr er R' L c S u d : R)
    (hi : i ≤ 2*o) (ho : 0 ≤ o)
    (over : dr+er+z ≤ 2*R'+r+2*o) (depth : L ≤ 2*d)
    (mass : 2*u ≤ 2*b+S+2*x-l-c)
    (walk : 6*S ≤ 2*(-4*(b+o)-r+2*i-2+2*l-3*(b+o)-d) +
        r+i+dr+er+3*(1+x)) :
    12*u ≤ 15*x-1-2*b-z+2*R'-6*c-L-2*l := by
  grind

theorem remainder (L t v f higher : R) (h : L=f+2*v+higher)
    (hh : 3*(t-v) ≤ higher) (hf : 0 ≤ f) :
    L-2*v ≤ 3*(L-2*t) := by
  grind

theorem square_exception (x L t v w len : R)
    (hx : 33*x ≤ 5) (hv : 0 ≤ v) (h : L-2*v ≤ 3*(L-2*t))
    (h' : 50*L ≤ 21 ∨ 50*(L-2*t) ≤ 7)
    (hw : w ≤ 1+x) (hl : len=1-L+2*v) :
    w ≤ 2*len ∧ 0 < len := by
  grind

theorem simple_or_square (s L t v g : R)
    (h : 2*g ≤ 2*(2*s-L+t)-4*(s-L+2*v)-3*(L-2*v))
    (ht : 2*t ≤ L) (hv : 0 ≤ v) : g ≤ 0 := by
  grind

/-- The leading derivative coefficient is the linear y twist.
    In the small-denominator-loss case, h is the number of high shift
    digits and e the lost depth of that coefficient. -/
theorem derivative_shift (v u j : Nat) (hv : 2 ≤ v) (hu : u ≤ v)
    (hj : 9*j < u) :
    let h := (v-j)/2
    0 < h ∧ j < v-h ∧ v+j ≤ 2*(v-h) ∧ v ≤ 3*h+j ∧ h+2*j ≤ v := by
  dsimp
  omega

/-- Integer rounding is essential when v is odd. G includes the
    j-digit expense for summation over a singular denominator. -/
theorem derivative_gain (v u j h e E G : Nat)
    (hv₂ : 2 ≤ v) (hv : u ≤ v) (hh : h=(v-j)/2) (hj : j ≤ E) (h0 : 9*(E+e) < u)
    (hg : h+2*j ≤ e+4*G) : 9*j+u ≤ 9*(G+E+e) := by
  omega

theorem derivative_budget (x U : R) (hx : 1 ≤ 7*x) (hu : U ≤ 1+x) :
    U ≤ 9*x := by
  grind

/-- Both axes carry the same external zero restrictions; the extra
    internal losses need be paid only up to the total available gain. -/
theorem paired_refund (x a U V B m n : R) (ha : a ≤ x)
    (hu : 0 ≤ U) (hv : 0 ≤ V) (hb : B ≤ x) (hb' : B ≤ U+V)
    (hm : m=x ∨ m=a+U) (hn : n=x ∨ n=a+V) (ha' : 0 ≤ a) :
    a+B ≤ m+n := by
  grind

theorem completion (x b L t g w y r z paid B E : R)
    (hw : 0 ≤ w) (hp : w+y+B ≤ paid)
    (bound : 9*E ≤ 9*(b-g+6*x-3*(1+x)+L-2*t+w+2*y+2*B-2*paid)-2*r+2*z) :
    9*E ≤ 9*(-3+3*x+b+L-2*t-g)-2*r+2*z := by
  grind

theorem projection_kernel (D M H : Nat) :
    min (max D M) H ≤ min D (max H M) - min D M + min M H := by
  omega

theorem conditional_fourth (x N d e S u v : R)
    (mass : S=N+d) (weight : 2*u=2*N+d+e)
    (moment : N+2*e ≤ v) (short : 3*S ≤ 2*(1+x)+d) :
    4*u ≤ 2+2*x+v := by
  grind

theorem lifted_difference (x a b z t w M : R)
    (ha : a = 2*b-z) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (ht : 2 ≤ t) (common : t+4*b ≤ 2*(1+x+a)+w)
    (count : M ≤ 2*(1+x+a)-t ∨ M ≤ 2*(1+x+a)-t+2*t-w-4) :
    M ≤ 4*x+2*a := by
  grind

theorem projected_count (x a b z l r r₀ d m : R)
    (ha : a=2*b-z) (hz : 0 ≤ z)
    (hl : 0 ≤ l) (hr : r ≤ 2*x) (h₁ : r₀ ≤ d) (h₂ : d ≤ r+a)
    (bound : m ≤ d ∨ m ≤ d+2*(1+x+a-d)-(2-2*l)-(2*b-r₀)) :
    m ≤ 2*x+2*l+a := by
  grind

theorem translate (b z o N N' : R)
    (double_count : N+2*(b+o) ≤ N'+z+2*o) :
    N+(2*b-z) ≤ N' := by
  grind

theorem edge_transfer (N N' d e a b p S T X Y m u : R)
    (hn : N+a ≤ N') (cell : N' ≤ X+Y+m)
    (h : S=N+d) (h' : T=N'+d) (val : 2*u=2*(b-p+N)+d+e) :
    S+a ≤ T ∧ T-d ≤ X+Y+m ∧ d=2*(b-p+S-u)+e := by
  grind

/-- A known divisor is allowed to disappear in the output. Its lost
    degree is then paid for by the drop in output length. -/
theorem final_lifts (r s v w C count : R)
    (ht : 2 ≤ v) (loss : v+C ≤ r+s+w)
    (bound : count ≤ r+s-v ∨ count ≤ r+s-v+2*v-4-w) :
    count ≤ r+s-2 ∨ count ≤ 2*(r+s)-4-C := by
  grind

theorem mixed_lengths (r s t z a b : R)
    (first : a ≤ z-r+s+t-z) (second : b ≤ z-t+r+s-z) :
    a+b ≤ 2*s := by
  grind

theorem collision_cost (s d t X D r h w E : R)
    (hw : w=2*s+d-E) (h0 : E ≤ 2*s+d)
    (h1 : E ≤ 2*s+d+D-t) (h2 : E ≤ 2*s+d+X+r-t)
    (h3 : E ≤ 2*s+d+h-t) :
    0 ≤ w ∧ t ≤ D+w ∧ t ≤ X+r+w ∧ t ≤ h+w := by
  grind

/-- After a first stop there is one remaining operator norm; otherwise
    the estimate uses the Hilbert--Schmidt norm of a three-step word. -/
theorem stop_or_continue (L A B : R) (h : 3*L ≤ A+L ∨ 3*L ≤ B) :
    2*L ≤ A ∨ 3*L ≤ B := by
  grind

end TernarySignedDeletion
