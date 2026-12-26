import FixedResidueHughes.SquareAveraging

namespace FixedResidueHughes

theorem badPrimePeriod (p a b c : ℕ) (hp : p ∣ a) (hq : p ∣ b)
    (hr : p ∣ c) : p^3 ∣ a*b*c := by
  simpa [pow_succ] using Nat.mul_dvd_mul (Nat.mul_dvd_mul hp hq) hr

/-- The bad primes can stay at their full period. -/
theorem optimizedCubic (δ u ι r g f w : ℚ)
    (hd : 0 ≤ δ) (hu : 0 ≤ u) 
    (hc : 11*δ/2+2*u+ι < 1/4)
    (hr : 4*δ+u < r) (hr' : r ≤ 4*δ+u+ι)
    (hg : 0 ≤ g) (hf : 3*g ≤ f) (hw : 3*w ≤ f) :
    let θ := 1/2+δ
    let t := 2*δ+u-f+w
    2*t < r+u ∧ 2*t < 3*θ+u-1-f-(θ/2+g+r) ∧ 2*t < θ/2-g ∧
    (θ/2 ≤ r+g → t < 0) ∧
    2*t < 3*θ+u-1-f-(θ/2+r) := by
  dsimp only
  refine ⟨?_,?_,?_,fun _ => ?_,?_⟩ <;> linarith

theorem cubicLimit (δ u r : ℚ) (hd : 0 ≤ δ)
    (h : 2*(2*δ+u)<r+u)
    (h' : 2*(2*δ+u)<3*(1/2+δ)+u-1-((1/2+δ)/2+r)) :
    11*δ/2+2*u < 1/4 ∧ u < 1/8 := by constructor <;> linarith

theorem cubicExamples :
    let works := fun δ u : ℚ => 11*δ/2+2*u+11/100000 < 1/4
    works (9/1000) (1/10) ∧ works (1/100) (97/1000) ∧
    works (1/50) (69/1000) ∧ works (1/30) (33/1000) ∧
    works (45/1000) (1/1000) ∧ works 0 (1249/10000) := by
  norm_num

theorem bilinearWindow : (1/22 : ℚ) < 1137/25000 ∧
    (1/400:ℚ) < 251/100000 ∧ (1/2000:ℚ)*10 < 251/50000 ∧
    19*(1/22:ℚ)+45*(251/50000) > 1 := by norm_num

theorem smoothLeg (m n δ : ℚ)
    (hm : m ≤ 5/11) (hn : n ≤ 1414/10000)
    (hd : δ ≤ 1/198) :
    let q := 1/2+δ
    let h := q-1+m+n
    2*h+q/2 < m ∧ h < n ∧ 2*h < q ∧ q < 2/3 := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem smoothCrossing (m p : ℚ) (hm : m ≤ 5/11) (hp : p ≤ 1/11)
    (hc : 5/11 ≤ m+p) :
    1/2-1137/25000 < m+p ∧ m+p < 1/2+1137/25000 := by constructor <;> linarith

theorem openCrossing (m p t : ℚ) (ht : 0 < t) (hm : m ≤ 5/11)
    (hp : p ≤ 1/11) (hc : 5/11 ≤ m+p) :
    1/2-(1/22+t) < m+p ∧ m+p < 1/2+(1/22+t) := by constructor <;> linarith

theorem splitPair (a b c : ℚ) (h : a+b < 5/11)
    (ht : b ≤ 1414/10000 ∨ a+2*b ≤ 6/11) (hc : c ≤ b) :
    (a+b+c ≤ 5/11) ∨ (5/11 ≤ a+b+c ∧ a+b+c ≤ 6/11) ∨
    (a+b < 5/11 ∧ c ≤ 1414/10000) := by
  rcases ht with hb|hb
  · exact Or.inr (Or.inr ⟨h,hc.trans hb⟩)
  rcases le_total (a+b+c) (5/11) with hl|hl
  · exact Or.inl hl
  exact Or.inr (Or.inl ⟨hl,by linarith⟩)

theorem upperPair (a b : ℚ) (ha : a < 5/11) (hab : 6/11 < a+b)
    (hb : b ≤ 1414/10000) :
    1-a-b < 5/11 ∧ a < 5/11 ∧ b ≤ 1414/10000 := by
  exact ⟨by linarith,ha,hb⟩

theorem reverseChoice (a b c r d : ℚ) (hr : a+b+c+r=1)
    (h : 6/11 < a+b) (hb : b ≤ 1414/10000)
    (ha : a < 5/11) (hc : c ≤ b) (hd : d ≤ a/2) :
    r+c < 5/11 ∧ c ≤ 1414/10000 ∧ b+d < 5/11 ∧ c+d < 5/11 := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem fourthChoice (a b c d e : ℚ)
    (h : a+b+c+d < 5/11) (hab : b ≤ a) (hbc : c ≤ b)
    (hcd : d ≤ c) (he : e ≤ d) :
    e ≤ 1414/10000 ∧ a+b+c+d < 5/11 := by constructor <;> linarith

/-- The five smallest factors give either a central subset or a thin region. -/
theorem needSix (a b c d e f : ℚ) (h : a+b+c+d < 5/11)
    (hf : 1/11 ≤ f) (he : f ≤ e) (hd : e ≤ d) (hc : d ≤ c)
    (hb : c ≤ b) (ha : b ≤ a) :
    (5/11 ≤ b+c+d+e+f ∧ b+c+d+e+f ≤ 6/11) ∨
    (8/77 < d ∧ d < 5/44 ∧
      (a-8/77)+(b-8/77)+(c-8/77)+(d-8/77) < 3/77) := by
  rcases le_or_gt (b+c+d+e+f) (6/11) with hl|hl
  · exact Or.inl ⟨by linarith,hl⟩
  exact Or.inr ⟨by linarith,by linarith,by linarith⟩

theorem sixthVolume :
    (11:ℚ)^7*(3/77)^4/(24*24)*(1/44)^2/2 < 3/100000 := by norm_num

theorem unsievedFifths (i : ℕ) :
    ¬ ((5:ℚ)/11 ≤ (i:ℚ)/5 ∧ (i:ℚ)/5 ≤ 6/11) ∧
    (1414/10000:ℚ) < 1/5 ∧ (1/8:ℚ) < 2/5 := by
  refine ⟨fun h => ?_,by norm_num,by norm_num⟩
  rcases fifths i with hi|hi <;> linarith

theorem massCertificate :
    (69271+20106+7030+1410+791+3:ℚ)/100000 < 987/1000 ∧
    1-987/1000 > (1/100:ℚ) := by norm_num

theorem reversalLoss (A B C D E F G : ℚ)
    (h : A=B-C-D) (hd : D=E-F-G) (hg : 0 ≤ G) :
    B-C-E+F ≤ A ∧ A-(B-C-E+F)=G := by constructor <;> linarith

end FixedResidueHughes
