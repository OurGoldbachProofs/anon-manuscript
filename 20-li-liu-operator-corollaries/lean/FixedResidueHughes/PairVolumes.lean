import FixedResidueHughes.PairMinorant

namespace FixedResidueHughes

theorem trianglePrefix (c t N : ℚ) (hc : c ≠ 0) (ht : t ≠ 0) (hd : t-c ≠ 0) :
    (N+2*(t+3-c))/(c*(t-c)) = (N+6)/t*(1/c+1/(t-c))+2/c := by
  field_simp
  ring

theorem starPrefix (c t N a : ℚ) (hc : c ≠ 0) (ht : t ≠ 0) (hd : t-c ≠ 0) :
    2*(N-a)/(c*(t-c)) = 2*(N-a)/t*(1/c+1/(t-c)) := by
  field_simp
  ring

theorem cellRange (a b c A B C L N : ℚ)
    (ha : A ≤ a) (ha' : a < A+1) (hb : B ≤ b) (hb' : b < B+1)
    (hc : C ≤ c) (hc' : c < C+1) (ho : c ≤ N-a-b-c)
    (hl : N-a-b-c < L) :
    let r := N-A-B
    r-3-C < N-a-b-c ∧ N-a-b-c ≤ r-C ∧ 2*C ≤ r ∧ r-L-3 < C ∧
    (b+c < L → B+C < L) ∧ (N-L < b+c → N-L-2 < B+C) := by
  dsimp only
  refine ⟨?_,?_,?_,?_,fun _ => ?_,fun _ => ?_⟩ <;> linarith

theorem negativeBox (a b c : ℚ) (hab : a+b < bandLeft) (hc : c < min b lastShort) :
    a+b ≤ bandLeft ∧ c ≤ lastShort := ⟨hab.le,(lt_min_iff.mp hc).2.le⟩

theorem reverseBox (a b c : ℚ) (h : bandRight < a+b) (hb : b ≤ lastShort)
    (hc : c ≤ b) :
    1-a-b-c+c < bandLeft ∧ 2*bandWidth < a ∧ c < a := by
  unfold bandRight bandLeft at h
  unfold lastShort at hb
  unfold bandWidth bandRight bandLeft
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem sixthSimplex (a b c d e f : ℚ)
    (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c) (hde : e ≤ d) (hef : f ≤ e)
    (ha : a+b+c+d < bandLeft) (hx : bandRight < b+c+d+e+f) :
    (3*bandRight-2*bandLeft)/7 < d ∧ d < bandLeft/4 := by
  constructor <;> linarith

theorem smallVolumes :
    let z := bandWidth
    let L := bandLeft
    let b := lastShort
    let t := (3*bandRight-2*L)/7
    ((L-4*t)^4*(L/4-z)^2/(24^2*2) + L*(L-5*z)^5/120^2)/z^7 < 264/100000 ∧
    (L-3*b)^3/36*(2/(b^3*(1-L))+1/b^5) < 61/100000 := by
  norm_num [bandWidth,bandRight,bandLeft,lastShort]

theorem weightedLoss (p q r s f v g h : ℚ)
    (hp : p ≤ 16574/100000) (hq : q ≤ 65336/100000) (hr : r ≤ 9121/100000)
    (hs : s ≤ 379/100000) (hf : f ≤ 2916/100000) (hv : v ≤ 2750/100000)
    (hg : g ≤ 264/100000) (hh : h ≤ 61/100000) :
    p+q+r+s+f+v+g+h ≤ 97401/100000 ∧
    1/40 < 1-(p+q+r+s+f+v+g+h)-1/2000 := by
  constructor <;> linarith

end FixedResidueHughes
