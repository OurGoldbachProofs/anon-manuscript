module
public import QuarticDelPezzoAndKummerBrauerManin.QdpSigned

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdp

variable {K : Type} [CommRing K]

structure Quintic (K : Type) where
  a : K
  b : K
  c : K
  d : K
  e : K

def polynomial (P : Quintic K) (x : K) := x^5 + P.a*x^4 + P.b*x^3 + P.c*x^2 + P.d*x + P.e

def divided (P : Quintic K) (t x : K) :=
  t^4 + (x + P.a)*t^3 + (x^2 + P.a*x + P.b)*t^2 +
    (x^3 + P.a*x^2 + P.b*x + P.c)*t +
    x^4 + P.a*x^3 + P.b*x^2 + P.c*x + P.d

theorem divided_difference (P : Quintic K) (t x : K) :
    (t-x)*divided P t x = polynomial P t - polynomial P x := by
  unfold divided polynomial
  ring

theorem divided_at_root (P : Quintic K) {x : K} (h : polynomial P x = 0) (t : K) :
    (t-x) * divided P t x = polynomial P t := by rw [divided_difference,h,sub_zero]

theorem derivative_value (P : Quintic K) (x : K) :
    divided P x x = 5*x^4 + 4*P.a*x^3 + 3*P.b*x^2 + 2*P.c*x + P.d := by
  unfold divided
  ring

end Qdp
