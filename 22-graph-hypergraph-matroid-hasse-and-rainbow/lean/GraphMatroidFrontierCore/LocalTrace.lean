import GraphMatroidFrontierCore.TraceDigits
namespace GraphMatroidFrontier

-- Local ring computations. The ordered-table identities are inputs.
theorem tableDigit {K : Type} [Field K] (s u v b w a r : K)
    (three : (3:K) ≠ 0)
    (sB : s = -2*b) (wS : 3*w = 2*s) (diff : v-u = 3*b)
    (weight : 2*a = -2*s + v-u) (trace : 3*r = -4*a-6*s) :
    2*r = w := by
  apply mul_left_cancel₀ three
  linear_combination 2*trace-4*weight-4*diff-6*sB-wS

theorem allDigits {K : Type} [CommRing K] (m s a b w : K)
    (one : -8*a = w) (ws : 2*s = 3*w)
    (recurrence : 6*b = 6*m*a + (1-m)*s) :
    3*(8*b-(2-3*m)*w) = 0 := by
  linear_combination 4*recurrence-3*m*one+2*(1-m)*ws

theorem normSquare {K : Type} [CommRing K] (p n h a b c d t : K)
    (delta : n-h = p^2*b) (aug : a-h = p*c)
    (cong : 2*a*(n-h)+t = p^3*d) :
    n^2-h^2+t = p^3*(d-2*b*c+p*b^2) := by
  linear_combination cong+(n+h-2*a+p^2*b)*delta-2*p^2*b*aug

theorem smallWeight {K : Type} [CommRing K] (i j k : K) (h : i+j+k = -1) :
    3*(2*(-1)^2)+6*((i+j)+(i+k)+(j+k))+6 = 0 := by
  linear_combination 12*h

theorem highWeight {K : Type} [Field K] (x y f g e : K)
    (s : 2*x = e) (t : 2*y = -1) (ff : e*f = -1) (gg : g = -1)
    (two : (2:K) ≠ 0) : 6*(x*f+y*g) = 0 := by
  apply mul_left_cancel₀ two
  linear_combination 6*f*s+6*g*t+6*ff-6*gg

theorem evenLog {K : Type} [Field K] (x y a b r : K) (six : (6:K) ≠ 0)
    (left : 6*x = 2*r-a) (right : 6*y = 2*r-b) (same : a=b) : x=y := by
  apply mul_left_cancel₀ six
  linear_combination left-right-same

theorem shortStrip (p c f u l : ℤ) (fix : f = -8*p^4*c) (div : p^2 ∣ c)
    (orbits : u ≡ l*f [ZMOD p^6]) : p^6 ∣ u := by
  obtain ⟨d,hd⟩ := div
  obtain ⟨k,hk⟩ := orbits.dvd
  refine ⟨-8*l*d-k,?_⟩
  linear_combination l*fix-8*l*p^4*hd-hk

-- On even input words the three even columns form the edges of a triangle.
theorem triangleObstruction (x y z : ZMod 2) :
    ¬ (x+y=1 ∧ y+z=1 ∧ z+x=1) := by
  revert x y z
  decide +kernel

theorem burnside :
    9999360 + 10^2*21504 + 20^2*504 + 15^2*1536 + 30^2*32 + 20^2*24 + 24^2*15 =
    885*120^2 := by decide +kernel

end GraphMatroidFrontier
