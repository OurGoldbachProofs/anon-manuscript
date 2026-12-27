import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveDiscriminantsAndMalle.ZeroMajorant

noncomputable def remainder : ℝ := 2*Real.log 3 - 8/9 - 32/81

noncomputable def coefficientA : ℝ :=
  (3/4)*(8/9)+(3/8)*(32/81)+(9/32)*remainder

noncomputable def coefficientB : ℝ :=
  (9/16)*(32/81)+(27/64)*remainder

noncomputable def coefficientC : ℝ := (27/128)*remainder

noncomputable def beta : ℝ := 1 - coefficientA/2

noncomputable def poly (x : ℝ) : ℝ :=
  1 + coefficientA*x + coefficientB*x^2 + coefficientC*x^3

theorem coefficients :
    1 < coefficientA ∧ coefficientA < 2 ∧
    2*coefficientB < 2*coefficientA ∧ 3*coefficientC < 2*coefficientB ∧
    0 < coefficientC ∧ 0.46416 < beta ∧ beta < 0.46417 := by
  unfold beta coefficientA coefficientB coefficientC remainder
  constructor <;> repeat' first | constructor | linarith only [Real.log_three_gt_d9, Real.log_three_lt_d9]

theorem decreasing_weight (x : ℝ) (hx : 0 ≤ x) :
    coefficientA + 2*coefficientB*x + 3*coefficientC*x^2 < 2*poly x := by
  obtain ⟨_,ha,hb,hc,hd,_⟩ := coefficients
  unfold poly
  linarith only [ha, mul_le_mul_of_nonneg_right hb.le hx,
    mul_le_mul_of_nonneg_right hc.le (sq_nonneg x),
    mul_nonneg hd.le (pow_nonneg hx 3)]

noncomputable def term (x : ℝ) (i : ℕ) : ℝ := x^(i+1)/((i:ℝ)+1)

theorem logtail {x : ℝ} (h : |x| < 1) :
    HasSum (fun i => term x (i+2)) (-Real.log (1-x) - (x + x^2/2)) := by
  have a : HasSum (term x) (-Real.log (1-x)) := Real.hasSum_pow_div_log_of_abs_lt_one h
  have b := (hasSum_nat_add_iff' 2).mpr a
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, term,
    Nat.cast_zero, Nat.cast_one, one_add_one_eq_two, div_one, pow_one] using b

theorem power_majorant {x z : ℝ} (hx : 0 ≤ x) (hx' : x < 1)
    (hz : 0 ≤ z) (hz' : z ≤ 1) :
    -Real.log (1-x*z) - (x*z+(x*z)^2/2) ≤
      (-Real.log (1-x)-(x+x^2/2))*z^3 := by
  have h : |x*z| < 1 := by
    rw [abs_of_nonneg (mul_nonneg hx hz)]
    exact (mul_le_of_le_one_right hx hz').trans_lt hx'
  have h' : |x| < 1 := by rwa [abs_of_nonneg hx]
  apply hasSum_le _ (logtail h) ((logtail h').mul_right (z^3))
  intro i
  unfold term
  rw [mul_pow, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hx _)
  exact pow_le_pow_of_le_one hz hz' (by omega)

noncomputable def loss (z : ℝ) : ℝ := -Real.log (1-8/9*z)/2
noncomputable def first (z : ℝ) : ℝ := 2*z/3
noncomputable def second (z : ℝ) : ℝ := 4*(z-2*z^2)/9
noncomputable def third (z : ℝ) : ℝ := 8*(8*z^3-6*z^2)/27

theorem single_zero {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    loss z ≤ coefficientA*first z - coefficientB*second z + coefficientC*third z := by
  have h := power_majorant (x:=8/9) (by norm_num) (by norm_num) hz hz'
  rw [show (1:ℝ)-8/9 = ((3:ℝ)^2)⁻¹ by norm_num, Real.log_inv, Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  unfold loss first second third coefficientA coefficientB coefficientC remainder
  linarith only [h]

theorem ordinate (t : ℝ) :
    0 ≤ 9/(9+4*t^2) ∧ 9/(9+4*t^2) ≤ 1 ∧
      loss (9/(9+4*t^2)) = Real.log ((9+4*t^2)/(1+4*t^2))/2 := by
  refine ⟨by positivity, (div_le_one (by positivity)).mpr (by nlinarith), ?_⟩
  unfold loss
  rw [show (1:ℝ)-8/9*(9/(9+4*t^2)) = ((9+4*t^2)/(1+4*t^2))⁻¹ by field_simp; ring,
    Real.log_inv, neg_neg]

noncomputable def jet (u v w y : ℝ) : ℝ :=
  u-coefficientA*v+coefficientB*w-coefficientC*y

noncomputable def gammaJet (zetaThree : ℝ) : ℝ :=
  jet (-Real.log 2)
    ((2-Real.eulerMascheroniConstant-2*Real.log 2-Real.log Real.pi)/2)
    ((Real.pi^2/2-4)/4) ((16-14*zetaThree)/8)

/-- m is the real subfield degree, q the logarithm of the induced conductor,
ell the logarithm of the value at one. The e entries are the value and
derivatives of log L at two. -/
structure HadamardData (m q ell : ℝ) where
  t : ℕ → ℝ
  zetaThree : ℝ
  e₀ : ℝ
  e₁ : ℝ
  e₂ : ℝ
  e₃ : ℝ
  value : HasSum (fun i => loss (9/(9+4*(t i)^2)))
    (q/2-m*Real.log 2+e₀-ell)
  slope : HasSum (fun i => first (9/(9+4*(t i)^2)))
    (q/2+m*((2-Real.eulerMascheroniConstant-2*Real.log 2-Real.log Real.pi)/2)+e₁)
  curvature : HasSum (fun i => second (9/(9+4*(t i)^2)))
    (m*((Real.pi^2/2-4)/4)+e₂)
  cubic : HasSum (fun i => third (9/(9+4*(t i)^2)))
    (m*((16-14*zetaThree)/8)+e₃)

theorem sum_zeros {m q ell : ℝ} (P : HadamardData m q ell) :
    beta*q+m*gammaJet P.zetaThree + jet P.e₀ P.e₁ P.e₂ P.e₃ ≤ ell+q/2 := by
  have h := ((P.slope.mul_left coefficientA).sub
    (P.curvature.mul_left coefficientB)).add (P.cubic.mul_left coefficientC)
  have he := hasSum_le (fun i => single_zero (ordinate (P.t i)).1
    (ordinate (P.t i)).2.1) P.value h
  unfold beta gammaJet jet
  linarith only [he]

theorem uniform {m q ell : ℝ} (P : HadamardData m q ell)
    (hm : 0 ≤ m) (hq : 0 ≤ q) (J : ℝ)
    (arch : J - gammaJet P.zetaThree ≤ 1.52058)
    (euler : -m*J ≤ jet P.e₀ P.e₁ P.e₂ P.e₃) :
    0.46416*q - 1.52058*m ≤ ell + q/2 := by
  have hb := coefficients.2.2.2.2.2.1
  linarith only [mul_le_mul_of_nonneg_left arch hm, mul_le_mul_of_nonneg_right hb.le hq,
    sum_zeros P, euler]

theorem lower_log (i j : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    (i:ℝ)*0.6931471803+j*1.0986122885+2*(u/(u+2)) ≤
      Real.log (2^i*3^j*(1+u)) := by
  have h := le_hasSum (Real.hasSum_log_one_add hu) 0 (fun n _ => by positivity)
  norm_num at h
  rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  linarith only [h, mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) i),
    mul_le_mul_of_nonneg_left Real.log_three_gt_d9.le (Nat.cast_nonneg (α:=ℝ) j)]

theorem lower_log_cut : (7.23559:ℝ) ≤ Real.log 1388 := by
  have h := lower_log 4 4 (92/1296) (by norm_num)
  norm_num at h
  linarith only [h]

theorem upper_log_tau : Real.log (2*Real.pi) < 1.83788 := by
  rw [Real.log_lt_iff_lt_exp (by positivity)]
  apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (x:=1.83788) (by norm_num) 15)
  norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith only [Real.pi_lt_d6]

theorem imaginary_bound (d h : ℕ) (ell J : ℝ)
    (P : HadamardData 1 (Real.log d) ell)
    (ha : J - gammaJet P.zetaThree ≤ 1.52058)
    (he : -J ≤ jet P.e₀ P.e₁ P.e₂ P.e₃)
    (identity : Real.log (Real.pi*h) = ell + Real.log d/2) :
    0.46416 * Real.log d - 1.52058 ≤ Real.log (Real.pi*h) := by
  rw [identity]
  simpa only [mul_one] using uniform P (by norm_num) (Real.log_natCast_nonneg _) J ha
    (by simpa using he)

theorem quadratic_tail (d h : ℕ)
    (u : 0.46416 * Real.log d - 1.52058 ≤ Real.log (Real.pi*h))
    (hd : 1388 ≤ d) : 2 < h := by
  have hl := lower_log_cut.trans (Real.log_le_log (by norm_num)
    (show (1388 : ℝ) ≤ d by exact_mod_cast hd))
  by_contra! small
  have hp : Real.log (Real.pi*h) ≤ Real.log (2*Real.pi) := by
    rcases Nat.eq_zero_or_pos h with h0 | hpos
    · rw [h0, Nat.cast_zero, mul_zero, Real.log_zero]
      exact Real.log_nonneg (by linarith only [Real.pi_gt_three])
    apply Real.log_le_log (by positivity)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast small) Real.pi_pos.le
  linarith only [hp, hl, u, upper_log_tau]

theorem one_tail (d : ℕ)
    (u : 0.46416 * Real.log d - 1.52058 ≤ Real.log (Real.pi*(1:ℕ))) : d < 312 := by
  by_contra! hd
  have h := lower_log 5 2 (24/288) (by norm_num)
  norm_num at h u
  have hh := Real.log_le_log (by norm_num) (show (312:ℝ) ≤ d by exact_mod_cast hd)
  have hl := upper_log_tau
  rw [Real.log_mul (by norm_num) Real.pi_pos.ne'] at hl
  linarith only [u, h, hh, hl, Real.log_two_gt_d9]

end EffectiveDiscriminantsAndMalle.ZeroMajorant

#print axioms EffectiveDiscriminantsAndMalle.ZeroMajorant.coefficients
#print axioms EffectiveDiscriminantsAndMalle.ZeroMajorant.decreasing_weight
#print axioms EffectiveDiscriminantsAndMalle.ZeroMajorant.logtail
#print axioms EffectiveDiscriminantsAndMalle.ZeroMajorant.power_majorant
#print axioms EffectiveDiscriminantsAndMalle.ZeroMajorant.single_zero
#print axioms EffectiveDiscriminantsAndMalle.ZeroMajorant.ordinate
#print axioms EffectiveDiscriminantsAndMalle.ZeroMajorant.sum_zeros
#print axioms EffectiveDiscriminantsAndMalle.ZeroMajorant.uniform
#print axioms EffectiveDiscriminantsAndMalle.ZeroMajorant.lower_log
#print axioms EffectiveDiscriminantsAndMalle.ZeroMajorant.lower_log_cut
#print axioms EffectiveDiscriminantsAndMalle.ZeroMajorant.upper_log_tau
#print axioms EffectiveDiscriminantsAndMalle.ZeroMajorant.imaginary_bound
#print axioms EffectiveDiscriminantsAndMalle.ZeroMajorant.quadratic_tail
#print axioms EffectiveDiscriminantsAndMalle.ZeroMajorant.one_tail
#print axioms EffectiveDiscriminantsAndMalle.ZeroMajorant.remainder
#print axioms EffectiveDiscriminantsAndMalle.ZeroMajorant.coefficientA
#print axioms EffectiveDiscriminantsAndMalle.ZeroMajorant.coefficientB
#print axioms EffectiveDiscriminantsAndMalle.ZeroMajorant.coefficientC
#print axioms EffectiveDiscriminantsAndMalle.ZeroMajorant.beta
#print axioms EffectiveDiscriminantsAndMalle.ZeroMajorant.poly
#print axioms EffectiveDiscriminantsAndMalle.ZeroMajorant.term
#print axioms EffectiveDiscriminantsAndMalle.ZeroMajorant.loss
#print axioms EffectiveDiscriminantsAndMalle.ZeroMajorant.first
#print axioms EffectiveDiscriminantsAndMalle.ZeroMajorant.second
#print axioms EffectiveDiscriminantsAndMalle.ZeroMajorant.third
#print axioms EffectiveDiscriminantsAndMalle.ZeroMajorant.jet
#print axioms EffectiveDiscriminantsAndMalle.ZeroMajorant.gammaJet
#print axioms EffectiveDiscriminantsAndMalle.ZeroMajorant.HadamardData
