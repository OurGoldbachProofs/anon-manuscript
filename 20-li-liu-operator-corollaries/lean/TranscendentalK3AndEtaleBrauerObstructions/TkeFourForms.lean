import TranscendentalK3AndEtaleBrauerObstructions.TkeQuartic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TranscendentalK3AndEtaleBrauerObstructions
namespace Bielliptic.Four

variable {K : Type*} [CommRing K]

/-- Equations of the intersection of quadrics and the three coordinates of its image. -/
def qA (a b c d : K) : K :=
  -1*a^2 + 22*a*b - 132*a*c + 792*a*d - 66*b^2 + 792*b*c - 5040*b*d - 2520*c^2 + 32670*c*d - 105786*d^2

def qB (a b c d : K) : K :=
  -1*a^2 - 6*a*b + 66*a*c - 396*a*d + 33*b^2 - 396*b*c + 2376*b*d + 1188*c^2 - 15120*c*d + 49005*d^2

def lo (a b c d : K) : K :=
  81*a^2 - 486*a*b - 1458*a*c + 16038*a*d - 729*b^2 + 16038*b*c - 96228*b*d - 48114*c^2 + 577368*c*d -
    1837080*d^2

def hi (a b c d : K) : K :=
  87*a^2 - 72*a*b - 1188*a*c + 6264*a*d - 594*b^2 + 6264*b*c - 30294*b*d - 15147*c^2 + 181764*c*d - 595836*d^2

def norm (a b c d : K) : K :=
  1*a^4 + 108*a^3*c + 351*a^3*d - 54*a^2*b^2 - 351*a^2*b*c - 6804*a^2*b*d + 2430*a^2*c^2 + 6318*a^2*c*d -
    155763*a^2*d^2 + 117*a*b^3 + 972*a*b^2*c + 12636*a*b^2*d - 6318*a*b*c^2 + 11421*a*b*c*d + 199017*a*b*d^2 -
    12555*a*c^3 + 28431*a*c^2*d + 914166*a*c*d^2 - 3004209*a*d^3 - 243*b^4 - 26244*b^3*d + 13122*b^2*c^2 +
    85293*b^2*c*d - 590490*b^2*d^2 - 28431*b*c^3 - 236196*b*c^2*d + 1535274*b*c*d^2 + 3050865*b*d^3 +
    59049*c^4 - 3188646*c^2*d^2 + 6908733*c*d^3 - 14348907*d^4

structure Point (K : Type) [Field K] where
  a : K
  b : K
  c : K
  d : K
  eqA : qA a b c d = 0
  eqB : qB a b c d = 0
  nz : ¬(a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0)

noncomputable def realPoly (b : ℝ) : ℝ :=
  187*b^4-19668*b^3+351000*b^2-2298384*b+5210352

theorem realLift : Nonempty (Point ℝ) := by
  have cont : Continuous realPoly := by unfold realPoly; fun_prop
  obtain ⟨b,hb,e⟩ := intermediate_value_Icc (show (84:ℝ) ≤ 85 by norm_num)
    cont.continuousOn (show 0 ∈ Set.Icc (realPoly 84) (realPoly 85) by
      norm_num [realPoly, Set.mem_Icc])
  refine ⟨⟨99*b^2-1188*b+3708,b*(28*b-198),28*b-198,0,?_,?_,?_⟩⟩
  · unfold qA
    unfold realPoly at e
    linear_combination -3*e
  · unfold qB
    unfold realPoly at e
    linear_combination -3*e
  · intro h
    linarith [h.2.2.1,hb.1]

end Bielliptic.Four
end TranscendentalK3AndEtaleBrauerObstructions
