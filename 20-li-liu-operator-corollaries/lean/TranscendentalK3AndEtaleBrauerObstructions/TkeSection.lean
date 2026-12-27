import TranscendentalK3AndEtaleBrauerObstructions.TkeFourForms

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TranscendentalK3AndEtaleBrauerObstructions
namespace Bielliptic.Four

variable {R : Type*} [CommRing R]

def scale (b c d : R) : R :=
  -28*b + 198*c - 1188*d

def numerator (b c d : R) : R :=
  -99*b^2 + 1188*b*c - 7416*b*d - 3708*c^2 + 47790*c*d - 154791*d^2

def quart (b c d : R) : R :=
  -561*b^4 + 59004*b^3*c - 459432*b^3*d - 1053000*b^2*c^2 + 14722884*b^2*c*d - 50249970*b^2*d^2 +
    6895152*b*c^3 - 138259224*b*c^2*d + 912985020*b*c*d^2 - 1990817352*b*d^3 - 15631056*c^4 + 408747384*c^3*d
    - 3982238316*c^2*d^2 + 17157513636*c*d^3 - 27618457329*d^4

def db (b c d : R) : R :=
  -2244*b^3 + 177012*b^2*c - 1378296*b^2*d - 2106000*b*c^2 + 29445768*b*c*d - 100499940*b*d^2 + 6895152*c^3 -
    138259224*c^2*d + 912985020*c*d^2 - 1990817352*d^3

def dc (b c d : R) : R :=
  59004*b^3 - 2106000*b^2*c + 14722884*b^2*d + 20685456*b*c^2 - 276518448*b*c*d + 912985020*b*d^2 -
    62524224*c^3 + 1226242152*c^2*d - 7964476632*c*d^2 + 17157513636*d^3

def dd (b c d : R) : R :=
  -459432*b^3 + 14722884*b^2*c - 100499940*b^2*d - 138259224*b*c^2 + 1825970040*b*c*d - 5972452056*b*d^2 +
    408747384*c^3 - 7964476632*c^2*d + 51472540908*c*d^2 - 110473829316*d^3

def slope (b c d u v w : R) : R := u*db b c d+v*dc b c d+w*dd b c d

theorem substituteA (b c d : R) :
    qA (numerator b c d) (b*scale b c d) (c*scale b c d) (d*scale b c d) = quart b c d := by
  unfold qA numerator scale quart
  ring

theorem substituteB (b c d : R) :
    qB (numerator b c d) (b*scale b c d) (c*scale b c d) (d*scale b c d) = quart b c d := by
  unfold qB numerator scale quart
  ring

open Polynomial

noncomputable def slice (b c d u v w : R) : Polynomial R :=
  quart (C b+C u*X) (C c+C v*X) (C d+C w*X)

theorem atZero (b c d u v w : R) :
    aeval (0:R) (slice b c d u v w) = quart b c d := by
  simp [slice,quart]

set_option maxHeartbeats 1500000 in
theorem atZeroSlope (b c d u v w : R) :
    aeval (0:R) (derivative (slice b c d u v w)) = slope b c d u v w := by
  unfold slice quart slope db dc dd
  simp [derivative_mul,derivative_pow]
  ring

theorem zeroDerivative (a b c d : Polynomial R) (x : R)
    (e : aeval x a = 0) (f : aeval x b = 0) (g : aeval x c = 0) (h : aeval x d = 0) :
    aeval x (derivative (qA a b c d)) = 0 := by
  simp at e f g h
  simp [qA,derivative_mul,derivative_pow,e,f,g,h]

end Bielliptic.Four
end TranscendentalK3AndEtaleBrauerObstructions
