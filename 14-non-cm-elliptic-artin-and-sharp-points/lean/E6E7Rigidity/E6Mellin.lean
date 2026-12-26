import E6Laguerre
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000

namespace E6Mellin
open MeasureTheory Set E6Laguerre
noncomputable section

def A (x : ℝ) := (6+6*x+3*x^2+x^3)/x^4
def atom (n : ℕ) (x t : ℝ) := t^n * Real.exp (-x*t)

theorem basicInt (n : ℕ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (atom n x) (Ioi 0) := by
  unfold atom
  simpa only [Real.rpow_natCast,Real.rpow_one] using
    integrableOn_rpow_mul_exp_neg_mul_rpow (show (-1:ℝ) < n by linarith) zero_lt_one hx

theorem gamma (n : ℕ) {x : ℝ} (hx : 0 < x) :
    (∫ t in Ioi (0:ℝ), atom n x t) = (n.factorial:ℝ) / x^(n+1) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow zero_lt_one (show (-1:ℝ) < n by linarith) hx
  simp only [Real.rpow_natCast,Real.rpow_one,div_one,Real.Gamma_nat_eq_factorial,
    Real.rpow_neg hx.le,Real.rpow_add hx,mul_one] at h
  unfold atom
  rw [h,pow_succ,div_eq_inv_mul]

theorem large {x : ℝ} (hx : 0 < x) :
    (∫ t in Ioi (1:ℝ), atom 3 x t) = Real.exp (-x) * A x := by
  have him : (fun u : ℝ => 1+u) '' Ioi 0 = Ioi 1 := by
    ext v
    simp only [mem_image,mem_Ioi]
    constructor
    · rintro ⟨u,hu,rfl⟩
      linarith
    · intro hv
      exact ⟨v-1,by linarith,by ring⟩
  rw [← him,integral_image_eq_integral_abs_deriv_smul (f' := fun _ => 1)
    measurableSet_Ioi (fun u _ => ((hasDerivAt_id' u).const_add 1).hasDerivWithinAt)
    (fun _ _ _ _ e => add_left_cancel e)]
  have fe : ∀ t : ℝ, |(1:ℝ)| • atom 3 x (1+t) =
      Real.exp (-x) * ((atom 0 x t + 3 * atom 1 x t) + (3 * atom 2 x t + atom 3 x t)) := by
    intro t
    simp only [atom,abs_one,one_smul,mul_add,Real.exp_add,mul_one]
    ring
  simp_rw [fe]
  have h0 := basicInt 0 hx
  have h1 := (basicInt 1 hx).const_mul (3:ℝ)
  have h2 := (basicInt 2 hx).const_mul (3:ℝ)
  have h3 := basicInt 3 hx
  rw [integral_const_mul,integral_add (by exact h0.add h1) (by exact h2.add h3),
    integral_add h0 h1,integral_add h2 h3,integral_const_mul,integral_const_mul]
  simp only [gamma _ hx,A]
  norm_num [Nat.factorial]
  field_simp
  ring

def recip (x t : ℝ) := Real.exp (-x*t⁻¹)
theorem small (x : ℝ) : (∫ t in Ioc (0:ℝ) 1, recip x t) =
    Real.exp (-x) * I 1 0 x := by
  let f := fun u : ℝ => (1+u)⁻¹
  have him : f '' Ioi 0 = Ioo 0 1 := by
    ext v
    simp only [mem_image,mem_Ioi,mem_Ioo,f]
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨by positivity,inv_lt_one_of_one_lt₀ (by linarith)⟩
    · rintro ⟨ha,hb⟩
      exact ⟨v⁻¹-1,sub_pos.mpr (one_lt_inv₀ ha |>.mpr hb),by simp⟩
  have hd : ∀ u ∈ Ioi (0:ℝ), HasDerivWithinAt f (-(1:ℝ)/(1+u)^2) (Ioi 0) u := by
    intro u hu
    have h : 0 < u := hu
    exact (((hasDerivAt_id' u).const_add 1).inv (by positivity)).hasDerivWithinAt
  rw [integral_Ioc_eq_integral_Ioo,← him,integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hd (fun _ _ _ _ e => add_left_cancel (inv_injective e)),I,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro t _
  simp only [recip,f,K,smul_eq_mul,inv_inv,mul_add,mul_one,Real.exp_add,abs_div,abs_neg,
    abs_one,abs_of_nonneg (sq_nonneg (1+t))]
  norm_num
  ring

theorem zeroTerm : (∫ t in Ioc (0:ℝ) 1, 1-t^3) = (3:ℝ)/4 := by
  rw [← intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_sub
    intervalIntegrable_const (by exact (continuous_id.pow 3).intervalIntegrable _ _),
    integral_pow,intervalIntegral.integral_const]
  norm_num

theorem series {ι : Type} [Countable ι] (f : ι → ℝ → ℝ)
    (hf : ∀ i, IntegrableOn (f i) (Ioc 0 1))
    (hp : ∀ i, ∀ t ∈ Ioc (0:ℝ) 1, 0 ≤ f i t)
    (hs : Summable fun i => ∫ t in Ioc (0:ℝ) 1, f i t) :
    (∑' i, ∫ t in Ioc (0:ℝ) 1, f i t) = ∫ t in Ioc (0:ℝ) 1, ∑' i, f i t := by
  refine integral_tsum_of_summable_integral_norm hf ?_
  refine hs.congr (fun i => setIntegral_congr_fun measurableSet_Ioc ?_)
  intro t ht
  exact (Real.norm_of_nonneg (hp i t ht)).symm

-- The two summability assumptions concern the original energy and the dual theta at one.
theorem mellin {ι κ : Type} [Countable ι] [Countable κ]
    (x : ι → ℝ) (y : κ → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j)
    (sx : Summable fun i => 6 / x i ^ 4) (sy : Summable fun j => Real.exp (-y j))
    (poisson : ∀ t ∈ Ioc (0:ℝ) 1, (∑' i, atom 3 (x i) t) =
        1-t^3 + ∑' j, recip (y j) t) :
    (∑' i, 6 / x i ^ 4) = 3/4 + (∑' i, Real.exp (-x i)*A (x i)) +
      ∑' j, Real.exp (-y j) * I 1 0 (y j) := by
  let p i := ∫ t in Ioc (0:ℝ) 1, atom 3 (x i) t
  let q i := Real.exp (-x i) * A (x i)
  have hpos : ∀ i, ∀ t ∈ Ioc (0:ℝ) 1, 0 ≤ atom 3 (x i) t := by
    intro i t ht
    have h := ht.1
    unfold atom
    positivity
  have split : ∀ i, 6 / x i ^ 4 = p i + q i := by
    intro i
    have h := basicInt 3 (hx i)
    have g := gamma 3 (hx i)
    norm_num [Nat.factorial] at g
    rw [← g,← Ioc_union_Ioi_eq_Ioi zero_le_one,setIntegral_union
      (by exact disjoint_left.mpr (fun _ ha hb => not_lt.mpr ha.2 hb))
      measurableSet_Ioi (h.mono_set Ioc_subset_Ioi_self)
      (h.mono_set (Ioi_subset_Ioi zero_le_one)),large (hx i)]
  have sp : Summable p := by
    have hn : ∀ i, 0 ≤ p i := fun i => setIntegral_nonneg measurableSet_Ioc (hpos i)
    refine sx.of_nonneg_of_le hn (fun i => ?_)
    rw [split]
    have := hx i
    exact le_add_of_nonneg_right (by unfold q A; positivity)
  have sq : Summable q := (sx.sub sp).congr (fun i => by rw [split]; ring)
  let g (t : ℝ) := ∑' j, recip (y j) t
  have hb : ∀ j, ∀ t ∈ Ioc (0:ℝ) 1, recip (y j) t ≤ Real.exp (-y j) := by
    intro j t ht
    apply Real.exp_le_exp.mpr
    nlinarith [one_le_inv₀ ht.1 |>.mpr ht.2,hy j]
  have hgi : IntegrableOn g (Ioc 0 1) := by
    refine Integrable.mono' (integrableOn_const (C := ∑' j, Real.exp (-y j))
      (s := Ioc (0:ℝ) 1) (μ := volume) (by simp)) ?_ ?_
    · exact Measurable.aestronglyMeasurable (by unfold g recip; fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have sn := sy.of_nonneg_of_le (g := fun j => recip (y j) t)
      (fun j => (Real.exp_pos _).le) (fun j => hb j t ht)
    unfold g
    rw [Real.norm_of_nonneg (tsum_nonneg (g := fun j => recip (y j) t) (fun j => (Real.exp_pos _).le))]
    exact sn.tsum_le_tsum (fun j => hb j t ht) sy
  have hi : ∀ j, IntegrableOn (recip (y j)) (Ioc 0 1) := by
    intro j
    refine Integrable.mono' (integrableOn_const (C := Real.exp (-y j))
      (s := Ioc (0:ℝ) 1) (μ := volume) (by simp)) (by unfold recip; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (show 0 ≤ recip (y j) t from (Real.exp_pos _).le)]
    exact hb j t ht
  have sy' : Summable fun j => ∫ t in Ioc (0:ℝ) 1, recip (y j) t := by
    refine sy.of_nonneg_of_le (fun j => integral_nonneg (fun t => (Real.exp_pos _).le)) ?_
    intro j
    have h := setIntegral_mono_on (hi j) (integrableOn_const (C := Real.exp (-y j)) (by simp))
      measurableSet_Ioc (hb j)
    simpa using h
  have hsum : (∑' i, p i) = 3/4 + ∑' j, Real.exp (-y j) * I 1 0 (y j) := by
    rw [series (fun i => atom 3 (x i)) (fun i => (basicInt 3 (hx i)).mono_set
      Ioc_subset_Ioi_self) hpos sp,setIntegral_congr_fun measurableSet_Ioc poisson,
      integral_add (by exact (show Continuous (fun t : ℝ => 1-t^3) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self) hgi,zeroTerm]
    congr 1
    have hv := series (fun j => recip (y j)) hi (fun _ _ _ => (Real.exp_pos _).le) sy'
    simp_rw [small] at hv
    exact hv.symm
  simp_rw [split]
  rw [sp.tsum_add sq,hsum]
  unfold q
  ring
end
end E6Mellin

#print axioms E6Mellin.basicInt
#print axioms E6Mellin.gamma
#print axioms E6Mellin.large
#print axioms E6Mellin.small
#print axioms E6Mellin.zeroTerm
#print axioms E6Mellin.series
#print axioms E6Mellin.mellin
