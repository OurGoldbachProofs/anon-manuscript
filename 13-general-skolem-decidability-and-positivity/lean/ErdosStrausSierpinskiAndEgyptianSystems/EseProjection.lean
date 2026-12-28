module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Ese

/-- Coordinates before restoring the factors of the denominator. -/
def Balance (k s t x y z : ℕ) : Prop :=
  k*x*y*z = t*y*z+s*x*(y+z)

def Surface (k s t a b c d : ℕ) : Prop :=
  k*a*b*c*d = s*(a+b)+t*c

variable {k n s t a b c d x y z : ℕ}

theorem restore (hs : 0 < s) (ht : 0 < t) :
    Balance k s t x y z ↔
      k*(x*s)*(y*t)*(z*t) = s*t*((x*s)*(y*t)+(x*s)*(z*t)+(y*t)*(z*t)) := by
  unfold Balance
  rw [← mul_left_cancel_iff_of_pos (show 0 < s*t*t by positivity)]
  ring_nf

theorem project (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    Surface k s t a b c d ↔ Balance k s t (a*b*d) (a*c*d) (b*c*d) := by
  unfold Balance Surface
  rw [← mul_left_cancel_iff_of_pos (show 0 < a*b*c*d^2 by positivity)]
  ring_nf

theorem Surface.triple (hs : 0 < s) (ht : 0 < t) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (eq : Surface k s t a b c d) :
    Triple k (s*t) (a*b*d*s) (a*c*d*t) (b*c*d*t) :=
  ⟨by positivity,by positivity,by positivity,(restore hs ht).mp ((project ha hb hc hd).mp eq)⟩

theorem typeOne (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (eq : k*a*b*c*d = n*(a+b)+c) : Sol k n := by
  have e : Surface k n 1 a b c d := by simpa [Surface] using eq
  exact ⟨a*b*d*n,a*c*d,b*c*d,by simpa only [mul_one] using e.triple hn (by decide) ha hb hc hd⟩

theorem typeTwo (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (eq : k*a*b*c*d = a+b+n*c) : Sol k n := by
  have e : Surface k 1 n a b c d := by simpa [Surface] using eq
  exact ⟨a*b*d*1,a*c*d*n,b*c*d*n,by simpa only [one_mul] using e.triple (by decide) hn ha hb hc hd⟩

end Ese
