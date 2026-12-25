import LocalDepth

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

namespace TernarySignedDeletion
open Std Lean.Grind

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- The two orientation costs and the nonzero extension count. -/
theorem geometry (x L t k v : R)
    (range : 7*x ≤ 1)
    (hk : (L ≤ 2*x ∧ k=L-t) ∨ (2*x ≤ L ∧ 2*k=L-2*t+2*x))
    (h : v ≤ 2*x-L+t ∨ 2*v ≤ 2*x-L+2*t ∨ 2*v ≤ 9*x-1-L+2*t) :
    v ≤ 2*x-k := by
  grind

theorem screening (x b l z r k L t c : R)
    (hx : 7*x + 100*c ≤ 1) (hc : 0 < c)
    (hx0 : 0 ≤ x) (hl : 0 ≤ l) (hz : z ≤ r) (hb : z ≤ 2*b) (hr : 0 ≤ r)
    (hL : r + 2*t ≤ L)
    (hk : (L ≤ 2*x ∧ k=L-t ∧ 0 ≤ t) ∨ (2*x ≤ L ∧ 2*k=L-2*t+2*x))
    (keep : 2*b+l+k ≤ 2*x+z+2*c) :
    r ≤ 2*k ∧ b+l ≤ 2*x+2*c ∧ 7*b < 2 ∧ 1+x+4*b-z+2*l < 2 := by
  grind

/-- Arithmetic prefactor after Hölder on the common support. -/
theorem common_support (b o r i p : R)
    (hi : i ≤ 2*o) (hr : 0 ≤ r)
    (hp : p = -4*(b+o)-r+2*i) :
    p ≤ -4*b := by
  grind

theorem coarse_long (x b j k o l r i rd re c S u : R)
    (hj : j+k=b+o) (hk : 0 ≤ k) (hl : 0 ≤ l)
    (hi : i ≤ 2*o) (hr : rd+re=r+i) (he : 0 ≤ re)
    (mass : 2*u ≤ 2*b+S+2*x-l-c)
    (walk : 6*S ≤ 2*(-4*(b+o)-r+2*i + 4*x-2*j+rd-1+l-3*k)+re) :
    6*u ≤ 10*x-1-3*c := by
  grind

theorem coarse_short (x b o l z r i dr er R' L c S u d : R)
    (hl : 0 ≤ l) (hi : i ≤ 2*o) (ho : 0 ≤ o)
    (over : dr+er+z ≤ 2*R'+r+2*o) (depth : L ≤ 2*d)
    (mass : 2*u ≤ 2*b+S+2*x-l-c)
    (walk : 6*S ≤ 2*(-4*(b+o)-r+2*i-2+2*l-3*(b+o)-d) +
        r+i+dr+er+3*(1+x)) :
    12*u ≤ 15*x-1-2*b-z+2*R'-6*c-L := by
  grind

theorem early_exit (x b z r L t k u c : R)
    (hx : 7*x+100*c ≤ 1) (hc : 0 < c) (hb : 0 ≤ b) (hz : 0 ≤ z)
    (hr : 0 ≤ r) (hL : r+2*t ≤ L)
    (stage : (2*x ≤ L ∧ 2*k = L-2*t+2*x) ∨
             (L ≤ 2*x ∧ k=2*x ∧ 0 ≤ t))
    (walk : 6*u ≤ 10*x-1-3*k ∨ 12*u ≤ 15*x-1-2*b-z+2*r-6*k-L) :
    u ≤ -c := by
  grind

/-- At fixed c the quadratic stationary calculation at repeated external
    sites gains one residue digit except at specified classes or paired zeros. -/
theorem completion (x b L t g w y E : R)
    (hw : 0 ≤ w) (hy : 0 ≤ y) (hw' : w ≤ x) (hy' : y ≤ x)
    (bound : E ≤ b-g + 6*x-3*(1+x)+L-2*t+ w + 2*y-4*(w+y) ∨
             E ≤ b-g + 6*x-3*(1+x)+L-2*t+ w + 2*y-4*x) :
    E ≤ -3+3*x+b+L-2*t-g := by
  grind

/-- For long actual differences, restriction by the known common divisor
    precedes lifting. The other branch uses just uniqueness. -/
theorem lifted_difference (x a b z t w M : R)
    (ha : a = 2*b-z) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (ht : 2 ≤ t) (common : t+4*b ≤ 2*(1+x+a)+w)
    (count : M ≤ 2*(1+x+a)-t ∨ M ≤ 2*(1+x+a)-t+2*t-w-4) :
    M ≤ 4*x+2*a := by
  grind

theorem projected_count (x a b z l r r₀ d m : R)
    (ha : a=2*b-z) (hz : 0 ≤ z) (hl : 0 ≤ l)
    (hr : r ≤ 2*x) (h₁ : r₀ ≤ d) (h₂ : d ≤ r+a)
    (bound : m ≤ d ∨ m ≤ d+2*(1+x+a-d)-(2-2*l)-(2*b-r₀)) :
    m ≤ 2*x+2*l+a := by
  grind

/-- All squared edge weights in the block have exponent d. N and N'
    are the exponents of the two edge counts, before and after translation. -/
theorem edge_transfer (N N' d e a b p S S' X Y m u : R)
    (hn : N+a ≤ N') (cell : N' ≤ X+Y+m)
    (h : S=N+d) (h' : S'=N'+d) (val : 2*u=2*(b-p+N)+d+e) :
    S+a ≤ S' ∧ 2*u ≤ 2*b-2*p+S+e+X+Y+m-a ∧
    d=2*(b-p+S-u)+e := by
  grind

theorem short_budget (x b p z g a t L l S S' d e u : R)
    (ha : a=2*b-z) (ht : 0 ≤ t) (hp : 0 ≤ p) (mask : z ≤ b+g+l+p)
    (lift : S+a ≤ S') (weight : d=2*(b-p+S-u)+e)
    (energy : 2*u ≤ 2*(b-p)+S+2*x-l-L+t)
    (size : e ≤ -3+3*x+b+L-2*t-g)
    (walk : 3*S' ≤ -4*b+2*(1+x+a)+d) :
    4*u ≤ 7*x-1 := by
  grind

theorem long_budget (x b a l k S S' e u m X Y : R)
    (lift : S+a ≤ S')
    (energy : 2*u ≤ 2*b+S+2*x-l-k)
    (size : e ≤ -3+3*x+b+k)
    (rows : 3*S' ≤ -4*b+4*x+2*a+S'-X)
    (cols : 3*S' ≤ -4*b+4*x+2*a+S'-Y)
    (cells : m ≤ 2*x+2*l+a)
    (edge : 2*u ≤ 2*b+S+e+X+Y+m-a) :
    8*u ≤ -3+19*x+b-2*k-l := by
  grind

/-- Two traces on one set of translated edges. The short row and short
    column bounds have identical right hand sides. -/
theorem signed_block (x b p z g a t L l S S' d e u m X Y c : R)
    (hx : 7*x+100*c ≤ 1) (hc : 0 < c)
    (ha : a=2*b-z) (ht : 0 ≤ t) (hp : 0 ≤ p) (hg : 0 ≤ g)
    (hl : 0 ≤ l) (hk : z ≤ L-t) (hL : 2*t ≤ L)
    (mask : z ≤ b+g+l+p) (keep : 2*b+l+L-t ≤ 2*x+z+2*c)
    (lift : S+a ≤ S') (weight : d=2*(b-p+S-u)+e)
    (energy : 2*u ≤ 2*(b-p)+S+2*x-l-L+t)
    (size : e ≤ -3+3*x+b+L-2*t-g)
    (rows : 3*S' ≤ -4*b+2*(1+x+a)+d ∨ 3*S' ≤ -4*b+4*x+2*a+S'-X)
    (cols : 3*S' ≤ -4*b+2*(1+x+a)+d ∨ 3*S' ≤ -4*b+4*x+2*a+S'-Y)
    (cells : m ≤ 2*x+2*l+a)
    (edge : 2*u ≤ 2*b-2*p+S+e+X+Y+m-a) :
    u ≤ -c := by
  have hs := short_budget x b p z g a t L l S S' d e u ha ht hp mask lift weight energy size
  rcases rows with h | r
  · have h' := hs h
    grind
  rcases cols with h | s
  · have h' := hs h
    grind
  have h := long_budget x b a l (L-t) S S' e u m X Y lift
    (by grind) (by grind) r s cells (by grind)
  grind

/-- Count usable translations, dividing by all possible preimages. -/
theorem translate (b z o N N' : R)
    (double_count : N+2*(b+o) ≤ N'+z+2*o) :
    N+(2*b-z) ≤ N' := by
  grind

theorem special_layers (x b z l L t c k u : R)
    (h : 1 ≤ 7*x) (ht : 0 ≤ t) (hc : 0 ≤ c) (hb : z ≤ 2*b) (hl : 0 ≤ l)
    (hL : L-2*t ≥ 9*x-1+4*c)
    (hk : k=L-t ∨ 2*k=L-2*t+2*x ∨ 2*k=L-2*t+1-5*x)
    (screen : 2*u ≤ 2*x-2*b+z-l-k) :
    u ≤ -c := by
  grind

/-- Top digits with a finite conductor of length w. v is the deficit of
    the top length relative to one. q2 bounds twice the column mass exponent. -/
theorem top_layers (s w v b j k z l r q2 u : R)
    (hs : 1 ≤ s) (hw : 0 ≤ w) (hv : 0 ≤ v) (hb0 : 0 ≤ b)
    (hl : 0 ≤ l) (hz : z ≤ w) (hr : r ≤ 2*k) (hb : b ≤ j+k)
    (cases' : 2*u ≤ s+w-3 ∨ 2*u ≤ 3*s+w+z+4*v-6-2*b-l ∨
      (2 ≤ s+4*b ∧ 2*u ≤ 3*s+w+z+4*v-4-2*b-l) ∨
      (q2 ≤ -4*j-2+2*l-6*k+s+r+2*w ∧
       4*u ≤ 4*b+q2+2*(3*s+w+4*v-4-3*l))) :
    4*u ≤ 7*s+4*w+8*v-10 := by
  grind

end TernarySignedDeletion
