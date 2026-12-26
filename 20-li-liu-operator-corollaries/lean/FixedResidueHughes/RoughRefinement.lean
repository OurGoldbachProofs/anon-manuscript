import FixedResidueHughes.SignedLevels
import FixedResidueHughes.SplitDeterminants

namespace FixedResidueHughes

theorem smallOrLargeExchange (u v z L : ℚ) (hz : z=1-2*L)
    (hu : u<L) (hv : v<L ∨ 1-L<v) (h : v-u ≤ z) : v<L := by
  rcases hv with h' | h' <;> linarith

theorem lowTriangleSpan (x y t w L : ℚ) (h : x+y+t+w=1)
    (hxy : x ≤ y) (ha : x+y<L) :
    (w<L ∧ y+t<L) ↔
      (1-L-x-y<t ∧ t<L-y ∧ x+t<L ∧ 1-L<x+w ∧ 1-L<y+w ∧ 1-L<t+w) := by
  constructor
  · rintro ⟨_,_⟩
    (repeat' apply And.intro) <;> linarith
  · rintro ⟨_,_,_,_,_,_⟩
    constructor <;> linarith

theorem lowStarSpan (x y t w L : ℚ) (h : x+y+t+w=1)
    (hL : L < 1/2) (ha : x+y<L) :
    (x+t<L ∧ x+w<L) ↔
      (1-L-y<t ∧ t<L-x ∧ x<t ∧ x<w ∧ 1-L<y+t ∧ 1-L<y+w ∧ 1-L<t+w) := by
  constructor
  · rintro ⟨_,_⟩
    (repeat' apply And.intro) <;> linarith
  · rintro ⟨_,_,_,_,_,_,_⟩
    constructor <;> linarith

theorem twoLowShapes (x y t w L : ℚ) (h : x+y+t+w=1)
    (hx : x≤y) (ht : y≤t) (hw : t≤w) (hL : L<1/2)
    (ha : x+t<L ∨ 1-L<x+t) (hb : y+t<L ∨ 1-L<y+t) :
    x+y<L ∧ x+t<L ∧ ((y+t<L ∧ 1-L<x+w) ∨ (x+w<L ∧ 1-L<y+t)) := by
  have hl : x+t<L := by rcases ha with ha|ha <;> linarith
  refine ⟨by linarith,hl,?_⟩
  rcases hb with hb|hb
  · exact Or.inl ⟨hb,by linarith⟩
  · exact Or.inr ⟨by linarith,hb⟩

theorem complementaryKernel (x y : ℚ) (hx : 0<x) (hy : 0<y) :
    (1/x+1/y)/(x+y)=1/(x*y) := by
  have h : 0 < x+y := by linarith
  field_simp
  exact add_comm y x

theorem multiplicityInLastCost (a l n j m k : ℚ) (hk : k=a-l+n-j) :
    l+2*(a-l)+k+(n-a+l)+j-m-2*n=2*a-l-m ∧
    l+2*(a-l)+(n-a+l)+j-2*n=a+j-n := by
  constructor <;> linarith

theorem simultaneousCost (a n e w j : ℚ) (hj : j=n-e-w) :
    a+n+j-2*n=a-e-w := by linarith

theorem determinantUnrestricted (a y g w n e j m η : ℚ)
    (ha : a ≤ y-g-w) (hg : 0 ≤ g) (hw : 0 ≤ w) (hh : 0 ≤ η)
    (he : y < e) (hm : m=2*η+y+e-g) (hj : j=n-e-w) (hn : n=1/2-η)
    (hc : 4*y+4*η+2*e<1) :
    3*a+m-j-n<0 ∧ 2*a<j ∧ 3*a<n ∧ 2*a<m ∧ a+j<n := by
  (repeat' apply And.intro) <;> linarith

theorem narrowComparison (δ η y e : ℚ)
    (h : (δ ≤ 35000 ∧ η ≤ 39500) ∨ (δ ≤ 32650 ∧ η ≤ 53500))
    (hy : y ≤ 4*δ+90) (he : e ≤ y+50) :
    4*y+4*η+2*e < 1000000 ∧ δ+η+e<320000 := by
  rcases h with ⟨_,_⟩|⟨_,_⟩ <;> constructor <;> linarith

theorem rejectedDiag (η δ e : ℚ) (h : 14500 ≤ η) (hd : 26000 ≤ δ)
    (he : e ≤ max 2000 (4*δ-2*η+1000)+50) : 27000 < 4*δ-e := by
  rcases le_total 2000 (4*δ-2*η+1000) with h'|h'
  · rw [max_eq_right h'] at he
    linarith
  · rw [max_eq_left h'] at he
    linarith

theorem newLossIntervals (a b c : ℚ) (ha : a ≤ 91458) (hb : b ≤ 89860)
    (hc : c ≤ 87000) :
    1-a/100000-1/2000>1/12 ∧ 1-b/100000-1/2000>1/10 ∧
    1-c/100000-1/2000>1/8 := by
  (repeat' apply And.intro) <;> linarith

end FixedResidueHughes
