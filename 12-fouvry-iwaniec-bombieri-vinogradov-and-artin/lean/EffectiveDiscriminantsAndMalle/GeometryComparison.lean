import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveDiscriminantsAndMalle.GeometryComparison

noncomputable def minkLog (n r : ℕ) : ℝ :=
  (2*((n:ℝ)*Real.log n-Real.log (Nat.factorial n)) +
    2*r*Real.log (Real.pi/4)) / n

theorem factorial_estimate (n : ℕ) :
    (n:ℝ)*Real.log n - Real.log (Nat.factorial n) ≤ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h | h
    · subst n
      norm_num
    have hn : (0:ℝ) < n := by exact_mod_cast h
    have hf : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    have hs : 0 < (n:ℝ)+1 := by positivity
    have hl := Real.log_le_sub_one_of_pos (div_pos hs hn)
    rw [Real.log_div hs.ne' hn.ne'] at hl
    have he := mul_le_mul_of_nonneg_left hl hn.le
    rw [mul_sub (n:ℝ) (_ / _) 1, mul_div_cancel₀ _ hn.ne'] at he
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Real.log_mul hs.ne' hf.ne']
    linarith only [he, ih]

theorem minkowski (n r : ℕ) (hn : 0 < n) : minkLog n r ≤ 2 := by
  unfold minkLog
  rw [div_le_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)]
  have hp := Real.log_le_sub_one_of_pos (show (0:ℝ) < Real.pi/4 by positivity)
  have ht : Real.log (Real.pi/4) ≤ 0 := by linarith only [hp, Real.pi_lt_four]
  linarith only [factorial_estimate n, mul_nonpos_of_nonneg_of_nonpos
    (Nat.cast_nonneg (α:=ℝ) r) ht]

theorem asymptotic (r : ℝ) (hr : 0 ≤ r) :
    2 + 0.98 < Real.log (4*Real.pi)+Real.eulerMascheroniConstant+r ∧
    Real.log (4*Real.pi)+Real.eulerMascheroniConstant+r <
      Real.log (8*Real.pi)+Real.eulerMascheroniConstant+r*Real.pi/2 := by
  have hl := Real.log_lt_log (by norm_num : (0:ℝ)<2^2*3)
    (show (2:ℝ)^2*3 < 4*Real.pi by linarith only [Real.pi_gt_three])
  rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl
  have hk := Real.log_lt_log (by positivity : (0:ℝ)<4*Real.pi)
    (show 4*Real.pi < 8*Real.pi by linarith only [Real.pi_pos])
  constructor
  · linarith only [hr, hl, Real.log_two_gt_d9, Real.log_three_gt_d9,
      Real.one_half_lt_eulerMascheroniConstant]
  · linarith only [hk, hr, mul_le_mul_of_nonneg_left Real.pi_gt_three.le hr]

theorem exponential_ratio (n r : ℕ) (hn : 0 < n) (x : ℝ) (hx : 2 + 0.9 ≤ x) :
    Real.exp (0.9*n)*Real.exp (minkLog n r*n) ≤ Real.exp (x*n) := by
  rw [← Real.exp_add, Real.exp_le_exp, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg n)
  linarith only [minkowski n r hn, hx]

theorem tower_checks :
    92368^10 < 1000^10 * (11^8 * 2^15 * 23^5 : ℕ) ∧
    1000^10 * (11^8 * 2^15 * 23^5 : ℕ) < 92369^10 ∧
    82100^12 < 1000^12 * (23^4 * (3*19*35509)^2 * 7*13*29*31 : ℕ) ∧
    1000^12 * (23^4 * (3*19*35509)^2 * 7*13*29*31 : ℕ) < 82101^12 ∧
    (9-2:ℕ)^2 ≥ 4*11 ∧ (7-2:ℕ)^2 ≥ 4*6 := by
  decide +kernel

/-- Endpoint logarithms in units of one hundred thousandth.
Each mode uses one width at both endpoints. -/
def table : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(2, 45159, 69315, 54246, 77410, 54373, 77514),
   (3, 76116, 100272, 92215, 124382, 92497, 124922),
   (4, 94200, 118357, 117883, 157266, 118371, 158215),
   (5, 106232, 130388, 136804, 182130, 137536, 183598),
   (6, 114888, 139044, 151500, 201553, 152503, 203522),
   (7, 121450, 145606, 163332, 217217, 164625, 219925),
   (8, 126617, 150774, 173115, 230293, 174708, 233670),
   (9, 130804, 154960, 181371, 241377, 183269, 245470),
   (10, 134273, 158429, 188455, 250799, 190660, 255566),
   (11, 137199, 161356, 194614, 259048, 197125, 264519),
   (12, 139705, 163862, 200031, 266255, 202845, 272388),
   (13, 141878, 166034, 204840, 272668, 207954, 279459),
   (14, 143781, 167937, 209145, 278413, 212554, 285846),
   (15, 145464, 169620, 213026, 283586, 216725, 291639),
   (16, 146964, 171120, 216547, 288266, 220530, 297029),
   (17, 148309, 172466, 219760, 292580, 224021, 301834),
   (18, 149525, 173681, 222705, 296456, 227238, 306340),
   (19, 150628, 174784, 225417, 300058, 230216, 310583),
   (20, 151634, 175791, 227925, 303416, 232984, 314479)]

def valid (r : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (n,m,M,u,U,v,V) := r
  2 ≤ n && n ≤ 20 && m+8000 ≤ u && M+8000 ≤ U && u < v && U < V

theorem finite_comparison :
    table.map Prod.fst = List.range' 2 19 ∧ table.all valid = true := by
  decide +kernel

noncomputable def line (s : ℝ) (a b : ℕ) : ℝ :=
  ((1-s)*a+s*b)/100000

theorem every_signature {n m M u U v V : ℕ} (h : (n,m,M,u,U,v,V) ∈ table)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    line s m M + 0.08 ≤ line s u U ∧ line s u U < line s v V := by
  have hv := List.all_eq_true.mp finite_comparison.2 _ h
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨⟨_,_⟩,a⟩,b⟩,c⟩,d⟩ := hv
  have h₁ : (m:ℝ) + 8000 ≤ u := by exact_mod_cast a
  have h₂ : (M:ℝ) + 8000 ≤ U := by exact_mod_cast b
  have h₃ : (u:ℝ) + 1 ≤ v := by exact_mod_cast c
  have h₄ : (U:ℝ) + 1 ≤ V := by exact_mod_cast d
  unfold line
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hs'),
      mul_le_mul_of_nonneg_left h₂ hs]
  · linarith only [mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr hs'),
      mul_le_mul_of_nonneg_left h₄ hs]

end EffectiveDiscriminantsAndMalle.GeometryComparison

#print axioms EffectiveDiscriminantsAndMalle.GeometryComparison.factorial_estimate
#print axioms EffectiveDiscriminantsAndMalle.GeometryComparison.minkowski
#print axioms EffectiveDiscriminantsAndMalle.GeometryComparison.asymptotic
#print axioms EffectiveDiscriminantsAndMalle.GeometryComparison.exponential_ratio
#print axioms EffectiveDiscriminantsAndMalle.GeometryComparison.tower_checks
#print axioms EffectiveDiscriminantsAndMalle.GeometryComparison.finite_comparison
#print axioms EffectiveDiscriminantsAndMalle.GeometryComparison.every_signature
#print axioms EffectiveDiscriminantsAndMalle.GeometryComparison.minkLog
#print axioms EffectiveDiscriminantsAndMalle.GeometryComparison.table
#print axioms EffectiveDiscriminantsAndMalle.GeometryComparison.valid
#print axioms EffectiveDiscriminantsAndMalle.GeometryComparison.line
