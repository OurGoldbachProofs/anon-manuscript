import FixedResidueHughes.SieveMesh

namespace FixedResidueHughes

/-- Finite differences implement inclusion and exclusion at each new face. -/
def boxDifference (t : ℚ) (φ : ℚ → ℚ) (x : ℚ) : ℚ := φ x - φ (x-t)

theorem fourFaces (t x : ℚ) (f : ℚ → ℚ) :
    boxDifference t (boxDifference t (boxDifference t (boxDifference t f))) x =
    f x-4*f (x-t)+6*f (x-2*t)-4*f (x-3*t)+f (x-4*t) := by
  unfold boxDifference
  rw [show x-t-t=x-2*t by ring,show x-2*t-t=x-3*t by ring,show x-3*t-t=x-4*t by ring]
  ring

theorem fiveFaces (t x : ℚ) (f : ℚ → ℚ) :
    boxDifference t (boxDifference t (boxDifference t (boxDifference t (boxDifference t f)))) x =
    f x-5*f (x-t)+10*f (x-2*t)-10*f (x-3*t)+5*f (x-4*t)-f (x-5*t) := by
  rw [boxDifference,fourFaces,fourFaces]
  rw [show x-t-t=x-2*t by ring,show x-t-2*t=x-3*t by ring,
      show x-t-3*t=x-4*t by ring,show x-t-4*t=x-5*t by ring]
  ring

theorem sixFaces (t x : ℚ) (f : ℚ → ℚ) :
    boxDifference t (boxDifference t (boxDifference t
      (boxDifference t (boxDifference t (boxDifference t f))))) x =
    f x-6*f (x-t)+15*f (x-2*t)-20*f (x-3*t)+15*f (x-4*t)-6*f (x-5*t)+f (x-6*t) := by
  rw [boxDifference,fiveFaces,fiveFaces]
  rw [show x-t-t=x-2*t by ring,show x-t-2*t=x-3*t by ring,
      show x-t-3*t=x-4*t by ring,show x-t-4*t=x-5*t by ring,show x-t-5*t=x-6*t by ring]
  ring

theorem sixthRemainder (a b c d e f z L : ℚ)
    (ha : a+b+c+d ≤ L) (hb : b ≤ a) (hc : c ≤ b) (hd : d ≤ c)
    (he : e ≤ d) (hf : f ≤ e) (hz : z ≤ d) :
    a-z ≤ L-4*z ∧ 1-(a+b+c+d+e+f) ≥ 1-3*L/2 ∧
      (1-L ≤ b+c+d+e+f → (3*(1-L)-2*L)/7 ≤ d) := by
  refine ⟨?_,?_,fun _ => ?_⟩ <;> linarith

theorem meshSixth :
    let L := sieveLeft
    let z := 1-2*L
    let t := (3-5*L)/7
    z < t ∧ z < (57/100)*(1-3*L/2) ∧
    (57/100)*((L-4*t)^4*(L/4-z)^2/(24^2*2*t^4*z^3)+
      (L-4*z)*(L-5*z)^5/(120^2*z^7)) < 93/100000 := by
  norm_num [sieveLeft]

theorem meshMass (a b c d e f g h : ℚ)
    (ha : a ≤ 13472/100000) (hb : b ≤ 66010/100000)
    (hc : c ≤ 8673/100000) (hd : d ≤ 13/100000) (he : e ≤ 28/100000)
    (hf : f ≤ 1/100000) (hg : g ≤ 3523/100000) (hh : h ≤ 3085/100000) :
    a+b+c+d+e+f+g+h+93/100000 ≤ 94898/100000 ∧
      1/20 < 1-(a+b+c+d+e+f+g+h+93/100000)-1/2000 := by
  constructor <;> linarith

end FixedResidueHughes
