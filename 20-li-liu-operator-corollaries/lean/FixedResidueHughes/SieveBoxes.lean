import FixedResidueHughes.CubicDual

namespace FixedResidueHughes

def lowerCut : ℚ := 45880/100000
def upperCut : ℚ := 1-lowerCut
def primeCut : ℚ := upperCut-lowerCut
def smallCut : ℚ := 15100/100000

theorem sieveWidth :
    1/22 > 1/2-lowerCut ∧ 1/2-lowerCut < 4121/100000 ∧
    1/2+4121/100000 > upperCut ∧ 3/320 > (1:ℚ)/198 ∧
    1/396 < (3:ℚ)/640 ∧ 1/2+3/320+3*primeCut < 1 ∧
    lowerCut/4 < smallCut ∧ primeCut < smallCut := by
  norm_num [primeCut,upperCut,lowerCut,smallCut]

theorem smoothWide (m n : ℚ) (hm : m ≤ lowerCut) (hn : n ≤ 1338/10000) :
    let q := (1:ℚ)/2+3/320
    let h := q-1+m+n
    2*h+q/2 < m ∧ h < n ∧ 2*h < q ∧ q < 2/3 ∧ m+2*n+5*q/2 < 2 := by
  dsimp only
  unfold lowerCut at hm
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

/-- The two dual coordinates are multiples of the same frequency. -/
theorem frequencyLine (x y u v t c a b : ℤ)
    (hx : x=t*v+c*a) (hy : y= -t*u+c*b) :
    c ∣ u*x+v*y := by
  use u*a+v*b
  rw [hx,hy]
  ring

theorem frequencyDifference (x y u v a b : ℤ) :
    (x+a)*v-(y+b)*u-(x*v-y*u)=a*v-b*u := by ring

theorem frequencyPacking (N H V C : ℚ) (hh : 0 < H) (hn : H ≤ N)
    (hv : N ≤ V) (hc : V*H=C) :
    (1+N/H)*(1+V/N) ≤ 4*C/H^2 := by
  have np : 0 < N := by linarith
  rw [← hc]
  calc
    _ ≤ (2*N/H)*(2*V/N) := by
      have ha : 1+N/H ≤ 2*N/H := by field_simp; linarith
      have hb : 1+V/N ≤ 2*V/N := by field_simp; linarith
      have vp : 0 < V := by linarith
      exact mul_le_mul ha hb (by positivity) (by positivity)
    _ = _ := by field_simp; ring

/-- Reducing the two denominators costs at most their common divisor. -/
theorem reducedPacking (N H V G : ℚ) (hg : 1 ≤ G)
    (hh : 0 < H) (hn : H ≤ N) (hv : N ≤ V) :
    (1+(N/G)/H)*(1+V/(N/G)) ≤ G*((1+N/H)*(1+V/N)) ∧
    1+H/(N/G) ≤ 2*G := by
  have gp : 0 < G := by linarith
  have np : 0 < N := by linarith
  have vp : 0 < V := by linarith
  have hn' : N/G ≤ N := by
    rw [div_le_iff₀ gp]
    nlinarith
  have ha : 1+(N/G)/H ≤ 1+N/H := by
    exact add_le_add le_rfl (div_le_div_of_nonneg_right hn' hh.le)
  have hb : 1+V/(N/G) ≤ G*(1+V/N) := by
    rw [show V/(N/G) = G*(V/N) by field_simp]
    linarith
  constructor
  · exact (mul_le_mul ha hb (by positivity) (by positivity)).trans_eq (by ring)
  · have hc : H/(N/G) ≤ G := by
      rw [div_le_iff₀ (by positivity : 0 < N/G),mul_div_cancel₀ _ gp.ne']
      exact hn
    linarith

theorem reducedTransfer (g e s : ℚ) (hg : 0 ≤ g) (he : e < s) :
    e-g+(g-2*s)/2 < 0 := by linarith

theorem recoveredRegions (a b : ℚ)
    (ha : (275/1000 ≤ a ∧ a ≤ 28/100) ∨ (412/1000 ≤ a ∧ a ≤ 418/1000))
    (hb : 142/1000 ≤ b) (hb' : b ≤ 148/1000) :
    21/100 < a ∧ a < 2*(21/100) ∧ primeCut < b ∧ b < 2*primeCut ∧
    b < smallCut ∧ 1338/10000 < b ∧ a < lowerCut ∧
    ((a+b < lowerCut ∧ upperCut < a+2*b) ∨ upperCut < a+b) := by
  unfold primeCut upperCut lowerCut smallCut
  rcases ha with ⟨_,_⟩|⟨_,_⟩
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,Or.inl ⟨?_,?_⟩⟩ <;> linarith
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,Or.inr ?_⟩ <;> linarith

/-- One joint shift on the two smooth frequencies. -/
theorem smoothPairBudget (m n a : ℚ) (hm : m ≤ lowerCut) (hn : n ≤ smallCut)
    (ha : 16979/100000 ≤ a) (hb : a ≤ 16980/100000) :
    let q := (1:ℚ)/2+3/320
    let t := q-1+m+n
    let E := 2*t+q/2-m
    let s := E+2/100000
    let C := q-a
    t < n ∧ 2*t < q ∧ E < n ∧
      (-1/100000 ≤ E →
       0 < s ∧ s < t ∧ t < a ∧ 2*(q-m) < a ∧ n < C-t ∧
       2*s < 2*t-a ∧ 2*s < 2*t-C/2) := by
  dsimp only
  unfold lowerCut at hm
  unfold smallCut at hn
  refine ⟨by linarith,by linarith,by linarith,?_⟩
  intro h
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem smoothPairLimit (m n q a : ℚ) :
    let t := q-1+m+n
    let E := 2*t+q/2-m
    (2*E < 2*t-a ∧ 2*E < 2*t-(q-a)/2 → n+5*q/3 < 1) ∧
    (n+5*q/3 < 1 → 2*E < 2*t-q/3 ∧ 2*E < 2*t-(q-q/3)/2) := by
  dsimp only
  exact ⟨fun ⟨_,_⟩ => by linarith, fun _ => ⟨by linarith,by linarith⟩⟩

theorem smoothPairNeed :
    let q := (1:ℚ)/2+3/320
    lowerCut+2*smallCut+5*q/2-2 = 2739/80000 ∧
    smallCut+5*q/3+1/24000=1 := by
  norm_num [lowerCut,smallCut]

theorem smoothWideCrossing (m p : ℚ) (hm : m ≤ lowerCut)
    (hp : p ≤ primeCut) (hc : lowerCut ≤ m+p) :
    1/2-4121/100000 < m+p ∧ m+p < 1/2+4121/100000 := by
  unfold primeCut upperCut lowerCut at *
  constructor <;> linarith

theorem lowWide (a b c : ℚ) (hs : a+b < lowerCut)
    (hc : c ≤ b) (h : b ≤ smallCut ∨ a+2*b ≤ upperCut) :
    a+b+c ≤ lowerCut ∨ (lowerCut ≤ a+b+c ∧ a+b+c ≤ upperCut) ∨
      (a+b < lowerCut ∧ c ≤ smallCut) := by
  rcases h with h|h
  · exact Or.inr (Or.inr ⟨hs,hc.trans h⟩)
  rcases le_or_gt (a+b+c) lowerCut with ht|ht
  · exact Or.inl ht
  exact Or.inr (Or.inl ⟨ht.le,by linarith⟩)

theorem highWide (a b c r : ℚ) (hr : a+b+c+r=1)
    (h : upperCut < a+b) (ha : a < lowerCut) (hb : b ≤ smallCut) :
    r+c < lowerCut ∧ 2*primeCut < a ∧ b < a ∧ r+c > primeCut := by
  unfold primeCut upperCut lowerCut smallCut at *
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem smallTripleBox (a b t : ℚ) (ha : a ≤ 2*primeCut) (hb : b ≤ 2*primeCut)
    (ht : t ≤ 99/1000) :
    a+b < lowerCut ∧ 11*(3:ℚ)/640+2*t+1/1000000 < 1/4 := by
  unfold primeCut upperCut lowerCut at *
  constructor <;> linarith

theorem fourthWide (a b c d e : ℚ) (ha : b ≤ a) (hb : c ≤ b)
    (hc : d ≤ c) (he : e ≤ d) (h : a+b+c+d < lowerCut) :
    d < lowerCut/4 ∧ e < smallCut ∧ a+b+c+d+2*d < 3*lowerCut/2 := by
  unfold lowerCut smallCut at *
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem sixthWide (a b c d e f : ℚ) (h : a+b+c+d < lowerCut)
    (hf : primeCut ≤ f) (he : f ≤ e) (hd : e ≤ d) (hc : d ≤ c)
    (hb : c ≤ b) (ha : b ≤ a) :
    let t := (3*upperCut-2*lowerCut)/7
    (lowerCut ≤ b+c+d+e+f ∧ b+c+d+e+f ≤ upperCut) ∨
    ((b-primeCut)+(c-primeCut)+(d-primeCut)+(e-primeCut)+(f-primeCut) <
      lowerCut-5*primeCut ∧ a < lowerCut) ∨
    (t < d ∧ d < lowerCut/4 ∧
      (a-t)+(b-t)+(c-t)+(d-t) < lowerCut-4*t) := by
  dsimp only
  rcases lt_or_ge (b+c+d+e+f) lowerCut with hl|hl
  · right; left
    unfold primeCut upperCut lowerCut at *
    constructor <;> linarith
  rcases le_or_gt (b+c+d+e+f) upperCut with hu|hu
  · exact Or.inl ⟨hl,hu⟩
  right; right
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem sixthWideVolume :
    let t := (3*upperCut-2*lowerCut)/7
    (lowerCut*(lowerCut-5*primeCut)^5/(120*120)+
      (lowerCut-4*t)^4*(lowerCut/4-primeCut)^2/(24*24*2))/primeCut^7 <
        61/100000 := by
  norm_num [primeCut,upperCut,lowerCut]

theorem outerMesh (x y i j L U : ℚ)
    (hx : i ≤ x) (hy : j ≤ y) (hx' : x < i+1) (hy' : y < j+1)
    (hl : L ≤ i+j) (hu : i+j ≤ U-2) :
    L ≤ x+y ∧ x+y ≤ U := by constructor <;> linarith

theorem prefixRemoval (f : ℕ → ℤ) (a b c d : ℕ) :
    (f d-f a)-(f c-f b)=(f b-f a)+(f d-f c) := by ring

theorem sieveCertificate (x loss err p : ℚ) (hx : 0 < x)
    (hl : loss ≤ (68220+19556+6970+2423+2116+61)/100000*x)
    (he : err ≤ x/10000) (hp : x-loss-err ≤ p) :
    x/200 < p := by linarith

end FixedResidueHughes
