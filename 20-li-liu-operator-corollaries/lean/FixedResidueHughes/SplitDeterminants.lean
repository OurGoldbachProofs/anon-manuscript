import FixedResidueHughes.PlaneJunction

namespace FixedResidueHughes

theorem coloursAtZero {R : Type} [CommRing R] [IsDomain R]
    (j d w a b h : R) (hj : j ≠ 0) (hd : d ≠ 0) (hw : w ≠ 0)
    (hh : h = 0) (he : h+j*d*w*(a-b)=0) : a=b := by
  rw [hh,zero_add] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero (mul_ne_zero hj hd) hw))

theorem splitPlaces (h B k j d u v : ℤ) (hu : u ∣ B) (hv : v ∣ B-j*d) :
    u ∣ (h+B*k)-h ∧ v ∣ (h+B*k)-(h+j*d*k) := by
  constructor
  · simpa using dvd_mul_of_dvd_left hu k
  rw [show h+B*k-(h+j*d*k)=(B-j*d)*k by ring]
  exact dvd_mul_of_dvd_left hv _

theorem determinantScale (η Δ b c t g : ℚ)
    (hy : t = 4*Δ+2*b+c) :
    2*(Δ+η+b)+(2*Δ+b+c)-g = 2*η+t+b-g := by linarith

theorem rankCosts (a l n j m k : ℚ) (hk : k=a-l+n-j) :
    l+2*(a-l)+k+m-2*n = 3*a+m-j-n-2*l ∧
    l+2*(a-l)+k+(n-a+l)-2*n = 2*a-j-l ∧
    l+2*(a-l)+k+j-2*n=3*a-n-2*l ∧
    2*(a-l)+k+(n-a+l)+j-m-2*n=2*a-2*l-m ∧
    2*(a-l)+(n-a+l)+j-2*n=a-l+j-n := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

/-- The common divisor is averaged before the two colour moduli. -/
theorem colourBudget (a y w g n η e b v : ℚ)
    (ha : a ≤ y-g-w) (hg : 0 ≤ g) (hw : 0 ≤ w)
    (h : 4*y+4*η+2*e < 1) (hj : 2*y+e < n)
    (hn : 3*y < n) (hm : y < 2*η+e) (hp : y < e+v)
    (hb : 0 < b) (he : 0 < e) (heq : n = 1/2-η) :
    let m := 2*η+y+e-g
    let j := n-e-w
    3*a+m-j-n < 0 ∧ 2*a < j ∧ 3*a < n ∧ 2*a < m ∧
    a+j-n < v-g ∧ j < n ∧ 2*a < m+b := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

set_option maxHeartbeats 1800000 in
theorem twoColourRanges (δ η y e : ℚ)
    (hh : 14500 ≤ η)
    (hu : (δ ≤ 35000 ∧ η ≤ 75000) ∨ (δ ≤ 32650 ∧ η ≤ 106900))
    (hy : y ≤ 4*δ+90) (hl : max 2000 (4*δ-2*η+1000) ≤ e)
    (he : e ≤ max 2000 (4*δ-2*η+1000)+50) :
    4*y+4*η+2*e < 1000000 ∧ 2*y+e < 500000-η ∧ 3*y < 500000-η ∧
    y < 2*η+e ∧ y < e+2*δ+η ∧ 0 < e ∧ δ+η+e < 320000 ∧
    δ+32 < δ+η := by
  rcases le_total 2000 (4*δ-2*η+1000) with i|i
  · rw [max_eq_right i] at hl he
    rcases hu with ⟨_,_⟩|⟨_,_⟩ <;> (repeat' apply And.intro) <;> linarith
  · rw [max_eq_left i] at hl he
    rcases hu with ⟨_,_⟩|⟨_,_⟩ <;> (repeat' apply And.intro) <;> linarith

theorem nearCentreRange (δ η b : ℚ)
    (hd : δ ≤ 35000) (he : η ≤ 14500) (hb : b ≤ 21) :
    2*(2*δ+b)+2*(δ+η+b) < (500000-η-b)/2 := by linarith

theorem angleRange (a b c : ℚ)
    (ha : 606800 < a+b) (hb : 606800 < a+c) (hc : 606800 < b+c) :
    1000000-(a+b+c) < 89800 := by linarith

theorem liftedFreeSlots (δ u ρ g f : ℚ)
    (hc : (δ ≤ 35000 ∧ u ≤ 71000) ∨ (δ ≤ 32650 ∧ u ≤ 89800))
    (hr : 221000 ≤ ρ) (hr' : ρ ≤ 221100)
    (hg : 0 ≤ g) (hf : f ≤ 3*g) :
    let θ := 500000+δ
    let e := 2*(2*δ+u-2*g)
    e < ρ+u ∧ e < 3*θ+u-1000000-f-(θ-g+ρ)/2 ∧ e < (θ-g+ρ)/2 ∧
      (80000 ≤ g → e < 0) := by
  dsimp only
  rcases hc with ⟨_,_⟩|⟨_,_⟩ <;> refine ⟨?_,?_,?_,fun _ => ?_⟩ <;> linarith

end FixedResidueHughes
