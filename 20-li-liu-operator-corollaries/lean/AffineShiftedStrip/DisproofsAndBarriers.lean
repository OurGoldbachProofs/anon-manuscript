import AffineShiftedStrip.Resonance
import AffineShiftedStrip.VaughanAndExponents
namespace AffineShiftedStrip
open Filter Finset Asymptotics
noncomputable section

def weight (q a j : ℝ) := q^(-2*a*j) + q^(-j)
def strip (q a d m n : ℝ) :=
  Real.sqrt (weight q a m * weight q a n) / weight q a d

theorem weightPositive {q : ℝ} (hq : 1 < q) (a j : ℝ) : 0 < weight q a j := by
  have : 0 < q := by linarith
  unfold weight
  positivity

theorem weightAntitone {q a : ℝ} (hq : 1 < q) (ha : 0 ≤ a) :
    Antitone (weight q a) := by
  intro i j hij
  exact add_le_add (Real.rpow_le_rpow_of_exponent_le hq.le (by nlinarith))
    (Real.rpow_le_rpow_of_exponent_le hq.le (neg_le_neg hij))

theorem stripLower (q a d m n : ℝ) (hq : 1 < q) (hd : 0 ≤ d) (ha : a ≤ 1/2) :
    q^(2*a*d-a*(m+n))/2 ≤ strip q a d m n := by
  have hq0 : 0 < q := by linarith
  have h1 : q^(-d) ≤ q^(-2*a*d) :=
    Real.rpow_le_rpow_of_exponent_le hq.le (by nlinarith)
  have h2 : q^(-a*(m+n)) ≤ Real.sqrt (weight q a m * weight q a n) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq, ← Real.rpow_add hq0, show -a*(m+n)+ -a*(m+n) = -2*a*m + -2*a*n by ring,
      Real.rpow_add hq0]
    unfold weight
    exact mul_le_mul (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_right (by positivity)) (by positivity) (by positivity)
  unfold strip
  apply (div_le_div_iff₀ (by norm_num : (0:ℝ) < 2) (weightPositive hq a d)).mpr
  calc
    _ ≤ q^(2*a*d-a*(m+n)) * (q^(-2*a*d)+q^(-2*a*d)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl h1) (by positivity)
    _ = q^(-a*(m+n))*2 := by
      rw [mul_add, ← Real.rpow_add hq0, show 2*a*d-a*(m+n)+ -2*a*d = -a*(m+n) by ring]
      ring
    _ ≤ _ := by gcongr

theorem shortMass (q : ℝ) (hq : 2 ≤ q) (m : ℕ) (hm : 3 ≤ m) :
    2*((m:ℝ)+1) ≤ q^m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num; convert pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hq 3 using 1; norm_num
  | succ m _ ih =>
    rw [pow_succ]
    push_cast
    linarith only [ih,mul_le_mul_of_nonneg_left hq (show 0 ≤ q^m by positivity),
      Nat.cast_nonneg (α := ℝ) m]

/-- At d=m+1 the diagonal subtraction has removed the entire uncentered count. -/
theorem operatorA (q a L phi : ℝ) (hq : 2 ≤ q) (ha : 0 ≤ a)
    (m : ℕ) (hm : 3 ≤ m) (hL : q^m-((m:ℝ)+1) ≤ L) (hphi : 0 < phi) :
    let x := |strip q a (m+1) m m * (-(L^2)/(q^m*phi))|
    x = weight q a m / weight q a (m+1) * (L^2/(q^m*phi)) ∧
    q^(m+1)/(4*q*phi) ≤ x := by
  have hq' : 1 < q := by linarith
  have hpos : 0 < q := by linarith
  have hw := weightPositive hq' a m
  have hw' := weightPositive hq' a (m+1)
  have he : strip q a (m+1) m m = weight q a m / weight q a (m+1) := by
    rw [strip, ← sq, Real.sqrt_sq hw.le]
  dsimp only
  rw [he,neg_div,mul_neg,abs_neg,abs_of_nonneg (by positivity)]
  refine ⟨rfl, ?_⟩
  have hw1 := (one_le_div hw').mpr (weightAntitone hq' ha (show (m:ℝ) ≤ m+1 by linarith))
  have hl : q^m/2 ≤ L := by linarith [shortMass q hq m hm]
  calc
    _ = (q^m/2)^2/(q^m*phi) := by rw [pow_succ]; field_simp; norm_num
    _ ≤ L^2/(q^m*phi) := by gcongr
    _ ≤ _ := le_mul_of_one_le_left (by positivity) hw1

theorem textDifference (q a d m n L M phi : ℝ) (hq : 1 < q) (ha : a ≤ 1/2) (hd : 0 ≤ d)
    (hl : 0 ≤ L) (hlt : L < q^m) (hm : M ≤ q^n) (hp : 0 < phi) :
    (q^m-L)/(2*phi)*q^(2*a*d-(a+1/2)*m)*q^((1/2-a)*n) ≤
      strip q a d m n * ((q^(m+n)-L*M)*q^(-(m+n)/2)/phi) := by
  have hq0 : 0 < q := by linarith
  have he : (q^m-L)*q^n ≤ q^(m+n)-L*M := by
    rw [Real.rpow_add hq0, sub_mul]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hm hl) _
  calc
    _ = (q^(2*a*d-a*(m+n))/2)*(((q^m-L)*q^n)*q^(-(m+n)/2)/phi) := by
      rw [mul_assoc ((q^m-L)/(2*phi)), ← Real.rpow_add hq0]
      rw [show 2*a*d-(a+1/2)*m+(1/2-a)*n = 2*a*d-a*(m+n)+(n+ -(m+n)/2) by ring,
        Real.rpow_add hq0, Real.rpow_add hq0 n]
      ring
    _ ≤ _ := by
      have := stripLower q a d m n hq hd ha
      have : 0 < q^m-L := sub_pos.mpr hlt
      have hsp : 0 ≤ strip q a d m n := (show 0 ≤ q^(2*a*d-a*(m+n))/2 by positivity).trans
        (stripLower q a d m n hq hd ha)
      gcongr

theorem textUnbounded (q a d m L phi : ℝ) (hq : 1 < q) (ha : a < 1/2) (hd : 0 ≤ d)
    (hl : 0 ≤ L) (hlt : L < q^m) (hp : 0 < phi)
    (M : ℕ → ℝ) (hm : ∀ n : ℕ, M n ≤ q^(n:ℝ)) :
    Tendsto (fun n : ℕ => strip q a d m n * ((q^(m+(n:ℝ))-L*M n)*q^(-(m+n)/2)/phi))
      atTop atTop := by
  have : 0 < q := by linarith
  have : 0 < q^m-L := sub_pos.mpr hlt
  apply tendsto_atTop_mono (fun n : ℕ => textDifference q a d m n L (M n) phi hq ha.le hd hl hlt (hm n) hp)
  exact Tendsto.const_mul_atTop (by positivity)
    ((tendsto_rpow_atTop_of_base_gt_one q hq).comp
      (Tendsto.const_mul_atTop (sub_pos.mpr ha) tendsto_natCast_atTop_atTop))

theorem operatorB (a d g : ℝ) (ha : a ≤ 1/2) (hd : 0 ≤ d) :
    g^2/4 * (2:ℝ)^(2*a*d-(3*a+3/2)*g) ≤
    |strip 2 a d g (2*g) * ((0-(g^2+0)/2)*(2:ℝ)^(-(g+2*g)/2))| := by
  have h := stripLower 2 a d g (2*g) (by norm_num) hd ha
  have hs : 0 ≤ strip 2 a d g (2*g) := le_trans (by positivity) h
  rw [add_zero,zero_sub,neg_mul,mul_neg,abs_neg,abs_of_nonneg (by positivity)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h
    (show 0 ≤ (g^2/2)*(2:ℝ)^(-(g+2*g)/2) by positivity))
  rw [show 2*a*d-(3*a+3/2)*g = (2*a*d-a*(g+2*g)) + -(g+2*g)/2 by ring,
      Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  ring

theorem resonanceDiverges (a : ℝ) (ha : 0 < a) (g : ℕ → ℝ) (hg : ∀ d, 1 ≤ g d)
    (small : g =o[atTop] (fun n : ℕ => (n:ℝ))) :
    Tendsto (fun d : ℕ => g d^2/4 * (2:ℝ)^(2*a*d-(3*a+3/2)*g d)) atTop atTop := by
  have h := (small.const_mul_left (3*a+3/2)).def ha
  have hl : Tendsto (fun d : ℕ => 1/4 * (2:ℝ)^(a*d)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num)
      ((tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp
        (Tendsto.const_mul_atTop ha tendsto_natCast_atTop_atTop))
  apply tendsto_atTop_mono' atTop _ hl
  filter_upwards [h] with d h'
  rw [Real.norm_of_nonneg (Nat.cast_nonneg d)] at h'
  rw [Real.norm_eq_abs] at h'
  have he := (le_abs_self _).trans h'
  exact mul_le_mul (by nlinarith only [hg d, sq_nonneg (g d-1)])
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by linarith)) (by positivity)
    (by positivity)

end
end AffineShiftedStrip
