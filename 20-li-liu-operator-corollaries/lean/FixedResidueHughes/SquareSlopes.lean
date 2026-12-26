import FixedResidueHughes.LocalProducts

namespace FixedResidueHughes

theorem slopeCongruence (a b x y m u v t : ℤ)
    (ha : x-t*a=m*u) (hb : y-t*b=m*v) : m ∣ y*a-x*b := by
  use v*a-u*b
  linear_combination a*hb-b*ha

theorem slopeSeparation (a b x y m : ℤ) (ha : 0 < a) (hb : 0 < b)
    (h : x*b < y*a) (hd : m ∣ y*a-x*b) :
    (m:ℚ) / ((a:ℚ)*b) ≤ (y:ℚ)/b - (x:ℚ)/a := by
  have hu : m ≤ y*a-x*b := Int.le_of_dvd (by linarith) hd
  have ha' : (0:ℚ) < a := by exact_mod_cast ha
  have hb' : (0:ℚ) < b := by exact_mod_cast hb
  field_simp
  linarith [show (m:ℚ) ≤ (y:ℚ)*a-x*b by exact_mod_cast hu]

theorem slopePacking (f : ℕ → ℚ) (c : ℚ) (n : ℕ)
    (h : ∀ i, i < n → c ≤ f (i+1)-f i) : (n:ℚ)*c ≤ f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    linarith [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem liftedEquation (u v a b c k : ℤ) (h : u*a^2-v*b^2=k*c^2) :
    b^2 ∣ u*a^2-k*c^2 := by
  exact ⟨v,by linear_combination h⟩

/-- Order the two primitive lengths so the longer is the numerator. -/
theorem slopeArea (C r g h : ℚ) (hc : 4*r ≤ C) (hg : 0 ≤ g) (hh : g ≤ h) :
    4*r-2*h ≤ C/2+(2*r-g) := by linarith

theorem slopeCount (C T r g h : ℚ) :
    (4*r-T)+(C-T+2*g)-(4*r-2*h) = C-2*T+2*(g+h) ∧
    C-T+2*g-(4*r-2*h)=C-T-4*r+2*(g+h) := by constructor <;> ring

def residualTest (C T r s k : ℚ) : Prop :=
  4*r < C ∧ T < C ∧ 2*s < T ∧ T < 4*r ∧ k*s < C/2 ∧
  k*s+C/2 < 2*T ∧ k*s+C/2 < T+4*r

theorem residualTransfer (C T r s k g u v : ℚ)
    (hc : residualTest C T r s k) (hk : 2 ≤ k) (hg : 0 ≤ g)
    (hu : u ≤ g) (hv : v ≤ g) (hw : u+v ≤ g) :
    let t := k*(s-g)
    t < C/2 ∧ t+C/2 < 2*T-2*(u+v) ∧ t+C/2 < T+4*r-2*(u+v) ∧
    0 < T-2*u ∧ 0 < T-2*v ∨ s ≤ g := by
  rcases hc with ⟨_,_,_,_,_,_,_⟩
  dsimp only
  have := mul_le_mul_of_nonneg_right hk hg
  by_cases h : s ≤ g
  · exact Or.inr h
  exact Or.inl ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem stepTransfer (T s u g a k : ℚ) (hu : u ≤ g) (hg : 0 ≤ g)
    (hk : 2 ≤ k) (h : k*s < T-a) :
    k*(s-g) < T-2*u-a := by linarith [mul_le_mul_of_nonneg_right hk hg]

theorem sieveSquare (η r a b : ℚ)
    (he : 32/1000 ≤ η) (hh : η ≤ 4121/100000)
    (hr : η+3/320+2/1000000 ≤ r) (hr' : r ≤ η+3/320+4/1000000)
    (ha : 8000/100000 ≤ a) (ha' : a ≤ 8001/100000)
    (hb : 84/10000 ≤ b) (hb' : b ≤ 841/100000) :
    let δ := (3:ℚ)/320
    let d := 1/2+δ-2*r
    let T := 2*r+δ+η
    let s := 5*r+7*δ/2-1/4+15/1000000
    let S := max s (1/1000)
    δ < η ∧ δ+η < r ∧ 4*r+δ-η < d/2 ∧ 4*(r+δ)-d/2 < S ∧
    2*S < a ∧ 2*S < T-a ∧ 4*S < T-b ∧ 0 < S ∧
    residualTest (d-a-b) T r S 4 := by
  dsimp only [residualTest]
  rcases le_total (5*r+7*(3/320)/2-1/4+15/1000000) (1/1000:ℚ) with h|h
  · rw [max_eq_right h]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith
  · rw [max_eq_left h]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem slopeTriple (r a b c : ℚ)
    (hr : 38808/1000000 ≤ r) (hr' : r ≤ 38810/1000000)
    (ha : 91/1000 ≤ a) (ha' : a ≤ 9101/100000)
    (hb : 67/1000 ≤ b) (hb' : b ≤ 6701/100000)
    (hc : 19/1000 ≤ c) (hc' : c ≤ 1901/100000) :
    let δ := (97:ℚ)/5000
    let η := (19405:ℚ)/1000000
    let d := 1/2+δ-2*r
    let T := 2*r+δ+η
    let s := (12:ℚ)/1000
    5/264 < δ ∧ δ < η ∧ η+δ < r ∧ 4*r+δ-η < d/2 ∧ 4*(r+δ)-d/2 < s ∧
    2*s < a ∧ 2*s < T-a ∧ 4*s < T-b ∧ 8*s < T-c ∧
    residualTest (d-a-b-c) T r s 8 := by
  dsimp only [residualTest]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem slopeLimits (δ η r s : ℚ) (hr : η+δ < r)
    (hs : 5*r+7*δ/2-1/4 < s) :
    let d := 1/2+δ-2*r
    let T := 2*r+δ+η
    (d+14*s < 6*T → η+2*δ < 3/50) ∧
    (δ ≤ η → d+30*s < 7*T → δ < 7/360) ∧
    (δ ≤ η → d+62*s < 8*T → δ < 5/262) ∧
    (δ ≤ η → 8*s < T → δ < 1/51) := by
  dsimp only
  refine ⟨fun _ => ?_,fun _ _ => ?_,fun _ _ => ?_,fun _ _ => ?_⟩ <;> linarith

end FixedResidueHughes
