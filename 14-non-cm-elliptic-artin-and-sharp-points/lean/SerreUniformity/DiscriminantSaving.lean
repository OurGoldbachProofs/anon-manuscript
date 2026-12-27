import SerreUniformity.ShortWitness

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformity.DiscriminantSaving

open ShortWitness

/-- A linear majorant in the number of omitted primes, normalized at one. -/
theorem rootLine {k r L a b : ℝ} (hk : 1 ≤ k) (hr : 0 < r)
    (hlog : Real.log r ≤ L) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h0 : 2*r*L ≤ a^2) (h1 : 2*r*(L+1) ≤ 2*a*b) (h2 : 2*r ≤ b^2) :
    Real.sqrt (2*r*k*Real.log (r*k)) ≤ a + b*(k-1) := by
  have hn := sub_nonneg.mpr hk
  have hp : 0 < k := by linarith
  have hlog' : Real.log (r*k) ≤ L+(k-1) := by
    rw [Real.log_mul hr.ne' hp.ne']
    linarith [Real.log_le_sub_one_of_pos hp]
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity, ?_⟩
  apply le_trans (mul_le_mul_of_nonneg_left hlog' (by positivity))
  linarith [mul_le_mul_of_nonneg_right h1 hn, mul_le_mul_of_nonneg_right h2 (sq_nonneg (k-1))]

/-- The log discriminant budget charges a tame fraction of 1/2 or 2/3.
Each omitted unramified prime gives back at least m/2. -/
noncomputable def localBudget (D R T U d m : ℝ) :=
  m*D + (m-1)*R + m*T/2 + 2*m*U/3 + m*d*Real.log m

noncomputable def combined (D R T U d : ℝ) :=
  (129/5)*D + (989/40)*R + (129/10)*T + (86/5)*U + 128*d

structure Ledger where
  D : ℝ
  R : ℝ
  T : ℝ
  U : ℝ
  d : ℕ
  u : ℕ
  field : 0 ≤ D
  small : 0 ≤ R
  half : 0 ≤ T
  thirds : 0 ≤ U
  positive : 1 ≤ d

structure LogIntervals : Prop where
  six : Real.log 6 ≤ 18/10
  eight : Real.log 8 ≤ 209/100
  twelve : Real.log 12 ≤ 249/100
  sixteen : Real.log 16 ≤ 278/100
  twentyFour : Real.log 24 ≤ 318/100

def pays (x : Ledger) (m δ : ℝ) :=
  δ + m*x.u/2 ≤ localBudget x.D x.R x.T x.U x.d m

theorem oddCost (x : Ledger) (h : LogIntervals) (δ : ℝ) (hd : pays x 12 δ) :
    2*gm δ 6 (x.d+x.u) ≤ combined x.D x.R x.T x.U x.d := by
  have hp : (1:ℝ) ≤ x.d := by exact_mod_cast x.positive
  have hu : (0:ℝ) ≤ x.u := by positivity
  have hr := rootLine (by linarith : (1:ℝ) ≤ (x.d:ℝ)+x.u) (by norm_num) h.six
    (by norm_num : (0:ℝ) ≤ 465/100) (by norm_num : (0:ℝ) ≤ 5)
    (by norm_num) (by norm_num) (by norm_num)
  unfold pays localBudget at hd
  unfold combined gm
  push_cast
  linarith [x.small, mul_le_mul_of_nonneg_left h.twelve (show (0:ℝ) ≤ x.d by positivity)]

theorem twoGroupCost (x : Ledger) (h : LogIntervals) (δ : ℝ) (hd : pays x 16 δ) :
    gm δ 16 (x.d+x.u) ≤ combined x.D x.R x.T x.U x.d := by
  have hp : (1:ℝ) ≤ x.d := by exact_mod_cast x.positive
  have hu : (0:ℝ) ≤ x.u := by positivity
  have hr := rootLine (by linarith : (1:ℝ) ≤ (x.d:ℝ)+x.u) (by norm_num) h.sixteen
    (by norm_num : (0:ℝ) ≤ 95/10) (by norm_num : (0:ℝ) ≤ 7)
    (by norm_num) (by norm_num) (by norm_num)
  unfold pays localBudget at hd
  unfold combined gm
  push_cast
  linarith [x.field,x.small,x.half,x.thirds,
    mul_le_mul_of_nonneg_left h.sixteen (show (0:ℝ) ≤ x.d by positivity)]

theorem transpositionCost (x : Ledger) (h : LogIntervals) (δ : ℝ) (hd : pays x 24 δ) :
    gm δ 8 (x.d+x.u) ≤ combined x.D x.R x.T x.U x.d := by
  have hp : (1:ℝ) ≤ x.d := by exact_mod_cast x.positive
  have hu : (0:ℝ) ≤ x.u := by positivity
  have hr := rootLine (by linarith : (1:ℝ) ≤ (x.d:ℝ)+x.u) (by norm_num) h.eight
    (by norm_num : (0:ℝ) ≤ 58/10) (by norm_num : (0:ℝ) ≤ 5)
    (by norm_num) (by norm_num) (by norm_num)
  unfold pays localBudget at hd
  unfold combined gm
  push_cast
  linarith [mul_le_mul_of_nonneg_left h.twentyFour (show (0:ℝ) ≤ x.d by positivity)]

theorem rationalCut {R T U : ℝ} (h : LogIntervals) (hs : R ≤ Real.log 6)
    (ht : 0 ≤ T) :
    combined 0 R T U 1 ≤ (86/5)*(R+T+U)+142 := by
  unfold combined
  linarith [h.six]

theorem cancellation {δ : ℝ} (x : Ledger) (h : LogIntervals) {p : ℕ}
    (cases : (pays x 12 δ ∧ (p:ℝ) ≤ 2*gm δ 6 (x.d+x.u)) ∨
             (pays x 16 δ ∧ (p:ℝ) ≤ gm δ 16 (x.d+x.u)) ∨
             (pays x 24 δ ∧ (p:ℝ) ≤ gm δ 8 (x.d+x.u))) :
    (p:ℝ) ≤ combined x.D x.R x.T x.U x.d := by
  rcases cases with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · exact le_trans b (oddCost x h δ a)
  · exact le_trans b (twoGroupCost x h δ a)
  · exact le_trans b (transpositionCost x h δ a)

end SerreUniformity.DiscriminantSaving

#print axioms SerreUniformity.DiscriminantSaving.rootLine
#print axioms SerreUniformity.DiscriminantSaving.oddCost
#print axioms SerreUniformity.DiscriminantSaving.twoGroupCost
#print axioms SerreUniformity.DiscriminantSaving.transpositionCost
#print axioms SerreUniformity.DiscriminantSaving.rationalCut
#print axioms SerreUniformity.DiscriminantSaving.cancellation
