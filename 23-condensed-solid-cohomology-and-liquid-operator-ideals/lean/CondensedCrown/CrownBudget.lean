import CondensedZenith.DirectBudget

/-! The old price covers the complement of a short interval around its maximum.
Inside that interval a separate rank window is used. All powers are absolute. -/
noncomputable section
namespace CondensedCrown.Budget

def n : ℕ := 7000000000
def b : ℕ := 10500000000
def d : ℕ := 1312500000
def a : ℕ := 5040000000
def c : ℕ := 5520000000
def s : ℕ := 7200000000000000000
def allocation : ℕ := 41996000000000000000

def f (l b : ℕ) : ℝ := ((l:ℝ)^2+2*l*b)/3
def budget (l : ℕ) : ℝ :=
  (allocation:ℝ) - ((l*(n-l):ℕ):ℝ) + (l:ℝ)^2/2 - n - 20

theorem params : 0 < n ∧ d ≤ b ∧ n ≤ b-d ∧ c ≤ n := by norm_num [n,d,b,c]

theorem strict : (((n*b+allocation:ℕ):ℝ)/((n*b:ℕ):ℝ)) < 11/7 := by
  norm_num [allocation,n,b]

def cap (x : ℝ) : ℝ :=
  41996000000000000000 - x*(7000000000-x) + x^2/2 - 7000000000 - 20

lemma outside {x : ℝ} (h : ¬ (5940000000 ≤ x ∧ x ≤ 6060000000)) :
    (x^2+2*x*10500000000)/3 ≤ cap x := by
  have hh : 60000000^2 ≤ (x-6000000000)^2 := by
    rw [← sq_abs (x-6000000000)]
    apply pow_le_pow_left₀ (by norm_num)
    rw [le_abs]
    by_contra! hf
    exact h ⟨by linarith only [hf.2],by linarith only [hf.1]⟩
  unfold cap
  linarith only [hh]

lemma sampled {x : ℝ} (h : 5940000000 ≤ x) :
    2*7200000000000000000 + (x^2+2*x*6832500000)/3 ≤ cap x := by
  unfold cap
  linarith only [h,sq_nonneg (x-6000000000)]

def localPrice (x y : ℝ) :=
  2*y*(x-y)+(4/7+1/10000)*1312500000*y+((x-y)^2+2*(x-y)*1312500000)/3

lemma residual {x y : ℝ} (h : x ≤ 6060000000) :
    localPrice x y + y*9187500000 - 7200000000000000000 ≤ cap x := by
  unfold cap localPrice
  let z := (4350063:ℝ)/1600000*1000000000 + 2400000000
  have hh := sq_nonneg (x-6000000000-(y-z))
  have hy := sq_nonneg (y-z)
  unfold z at hh hy
  linarith only [h,hh,hy,sq_nonneg (x-6000000000)]

lemma uncut {x y : ℝ} (h : x ≤ 6060000000)
    (hk : ¬ (5040000000 ≤ y ∧ y ≤ 5520000000)) :
    localPrice x y + (y^2+2*y*9187500000)/3 ≤ cap x := by
  unfold cap localPrice
  by_cases ha : y ≤ 5040000000
  · linarith only [h,ha,sq_nonneg (x-6000000000),sq_nonneg (y-5040000000),
      sq_nonneg (x-6000000000-(y-5040000000))]
  have hc : 5520000000 ≤ y := le_of_not_gt fun hl =>
    hk ⟨le_of_not_ge ha,hl.le⟩
  linarith only [h,hc,sq_nonneg (x-6000000000),sq_nonneg (y-5520000000),
    sq_nonneg (x-6000000000-(y-5520000000))]

theorem cases_budget {l : ℕ} (hl : l ≤ n) :
    f l b ≤ budget l ∨
    (a ≤ c ∧ c ≤ b-d ∧ 2*(s:ℝ)+f l (d+c) ≤ budget l ∧
     ∀ k : ℕ, k ≤ l → l-k ≤ d →
       2*(k:ℝ)*(l-k:ℕ)+((4:ℝ)/7+1/10000)*d*k+f (l-k) d+((k*(b-d):ℕ):ℝ)-s ≤ budget l ∧
       (¬ (a ≤ k ∧ k ≤ c) →
         2*(k:ℝ)*(l-k:ℕ)+((4:ℝ)/7+1/10000)*d*k+f (l-k) d+f k (b-d) ≤ budget l)) := by
  have he : budget l = cap l := by
    rw [budget,Nat.cast_mul,Nat.cast_sub hl]
    norm_num [cap,allocation,n]
  rw [he]
  by_cases hh : 5940000000 ≤ (l:ℝ) ∧ (l:ℝ) ≤ 6060000000
  · refine Or.inr ⟨by norm_num [a,c],by norm_num [c,b,d],?_,?_⟩
    · simpa only [s,f,show d+c=6832500000 by decide,Nat.cast_ofNat] using sampled hh.1
    intro k hk _
    rw [f,Nat.cast_sub hk,Nat.cast_mul,show b-d=9187500000 by decide]
    refine ⟨?_,?_⟩
    · simpa only [localPrice,d,s,Nat.cast_ofNat] using residual (y := k) hh.2
    intro h
    have h' : ¬ (5040000000 ≤ (k:ℝ) ∧ (k:ℝ) ≤ 5520000000) := by
      unfold a c at h
      exact_mod_cast h
    simpa only [localPrice,f,d,Nat.cast_ofNat] using uncut hh.2 h'
  exact Or.inl (by simpa only [f,b,Nat.cast_ofNat] using outside hh)

end CondensedCrown.Budget
