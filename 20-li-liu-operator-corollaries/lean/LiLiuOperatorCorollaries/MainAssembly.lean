import LiLiuOperatorCorollaries.ShiftedStripEnvelope
import LiLiuOperatorCorollaries.FamilyKernel
import LiLiuOperatorCorollaries.BetaSpectrumAndDiscrepancy
import LiLiuOperatorCorollaries.ShortDivisorPeeling
import LiLiuOperatorCorollaries.DirectionalThresholdAndBarriers
import LiLiuOperatorCorollaries.CommunityInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
open Real Filter

def StripConclusion : Prop :=
  ∀ x : StripData, ShiftedStripAnalyticInput x → 0 < x.C → 0 < x.L →
  1 ≤ x.S → x.S ≤ x.L^2 → 0 ≤ x.a → x.a < 1/2 →
  let e := 1/2-x.a
  let H := x.S * exp (e * crossover x.L x.S) * (1 + min x.L e⁻¹)
  x.mass = x.main - (x.gram - x.diagonal - x.model) ∧
  x.op ≤ x.C * H ∧ x.traceCost ≤ x.L * (x.C * H) ∧
  (1 ≤ log x.L → e = 1/(4*log x.L) →
    x.Q * x.op ≤ x.C^2 * (5 * exp 1 * x.S * log x.L))

theorem theorem_2_1_shifted_strip : StripConclusion := by
  intro x h hc hl hs hls ha hb e H
  obtain ⟨⟨hQ,hq⟩,⟨hg,hm⟩,h₁,h₂,schur⟩ := h
  have hp : 0 < x.S := by linarith
  have he : 0 < e := sub_pos.mpr hb
  let D := crossover x.L x.S
  have hd : 0 ≤ D := mul_nonneg (by norm_num) (log_nonneg ((one_le_div hp).mpr hls))
  have hk : x.S ≤ x.S * exp (e*D) := le_mul_of_one_le_right hp.le
    (one_le_exp_iff.mpr (mul_nonneg he.le hd))
  obtain ⟨hop,ht⟩ := schur _ hk (by
    intro i
    rcases le_total (x.offset i) D with hi | hi
    · rw [← mul_assoc]
      exact (h₂ i).trans (by unfold e; gcongr)
    · rw [show x.S * exp (e*D) = x.L^2 * exp (-x.a*D) from
        (branch_crossing hl hp _ _).mpr rfl, ← mul_assoc]
      exact (h₁ i).trans (by
        gcongr _ * exp ?_
        exact mul_le_mul_of_nonpos_left hi (neg_nonpos.mpr ha)))
  have hu : x.op ≤ x.C * H := by unfold H; simpa only [mul_assoc, D, e] using hop
  refine ⟨by linarith, hu, ?_, ?_⟩
  · unfold H
    simpa only [mul_assoc, D, e] using ht
  · intro hlog heq
    have hopt : H ≤ 5 * exp 1 * x.S * log x.L := by
      unfold H
      rw [heq]
      exact optimized_strip hlog hs hl
    have hq' := (show 0 ≤ 1/x.C by positivity).trans hQ
    calc
      _ ≤ x.Q * (x.C * H) := mul_le_mul_of_nonneg_left hu hq'
      _ ≤ x.C * (x.C * (5 * exp 1 * x.S * log x.L)) := by
        have : 0 ≤ log x.L := by linarith
        exact mul_le_mul hq (mul_le_mul_of_nonneg_left hopt hc.le)
          (by unfold H; positivity) hc.le
      _ = _ := by ring

def ConductorConclusion : Prop :=
  ∀ {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (x : ConductorData H G), TwoConductorAnalyticInput x → 4 ≤ x.N → Even x.N →
    x.α₂ ≤ x.α → x.α ≤ x.β →
    ‖x.restricted‖ ≤ 2 * ‖x.T‖ ∧
    logMean x.N (-1) - logMean x.N 1 = 2*(Real.log 2 : ℂ) -
      (2*(ArithmeticFunction.vonMangoldt x.N : ℂ) +
        (if 4 ∣ x.N then 0 else 2*(ArithmeticFunction.vonMangoldt (x.N/2) : ℂ))) /
        x.N.totient ∧
    ∀ n m : ℤ, (∀ q ∈ ({x.N,2*x.N} : Finset ℕ), IsCoprime n (q:ℤ) ∧ IsCoprime m (q:ℤ)) →
    (x.N:ℤ) < 3*n → 3*n < 2*x.N → (x.N:ℤ) < 3*m → 3*m < 2*x.N →
    x.avg x.N n m - x.avg (2*x.N) n m = -(if n+m = x.N then 1 else 0)

theorem theorem_3_1_two_conductor : ConductorConclusion := by
  intro H G _ _ _ _ _ _ x h hn hev ha hb
  obtain ⟨orth,eq,restr⟩ := h
  refine ⟨?_, mean_log_conductor hn hev, ?_⟩
  · rw [eq]
    calc
      _ ≤ ‖x.R‖ * (‖x.T‖ * ‖ContinuousLinearMap.adjoint x.R‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ = ‖x.R‖^2 * ‖x.T‖ := by rw [ContinuousLinearMap.adjoint.norm_map]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (restr _ (hardy_restriction_bound ha hb)) (norm_nonneg _)
  · intro n m unit h₁ h₂ h₃ h₄
    have avg (q) (hq : q ∈ ({x.N,2*x.N} : Finset ℕ)) : x.avg q n m = oddProjector q n m :=
      orth q hq n m (unit q hq).1 (unit q hq).2
    rw [avg x.N (by simp), avg (2*x.N) (by simp)]
    exact central_odd_reflection hn h₁ h₂ h₃ h₄

def BetaConclusion : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (x : BetaData H), BetaKernelAnalyticInput x → 0 < x.L → 0 < x.c → 0 < x.C →
    (∀ i, Function.Injective (x.U i)) ∧
    x.c / x.C * x.L ≤ ‖x.U 0‖ ∧
    x.c / x.C * x.L^2 ≤ ∑' j, x.σ 0 j ∧
    (∑' j, x.σ 0 j ^ 2) ≤ x.C^2 * x.L^3 ∧
    x.c * x.L ≤ ‖x.U 1‖ * ∑' j, x.σ 1 j

theorem theorem_4_1_beta_spectrum : BetaConclusion := by
  intro H _ _ _ x h hl hc hC
  obtain ⟨tr,hm,lo,diff,supp,total⟩ := h
  have interp (i) := singular_interpolation_tsum _ _ (tr i).2.1 (tr i).2.2.1
  have hs : 0 ≤ ∑' j, x.σ 0 j ^ 2 := tsum_nonneg (fun _ => sq_nonneg _)
  have ht : 0 ≤ ∑' j, x.σ 0 j := tsum_nonneg (fun j => ((tr 0).2.2.1 j).1)
  have b := beta_spectral_orders hl hc hC (norm_nonneg _) ht
    (lo.trans_eq (sq_sqrt hs).symm) ((sq_sqrt hs).trans_le (interp 0)) hm (tr 0).2.2.2
  refine ⟨?_, b.1, b.2.1, (sq_sqrt hs).symm.trans_le b.2.2.1, diff.trans (interp 1)⟩
  intro i a b h
  exact sub_eq_zero.mp (total i _ (supp i (a-b) (by rw [map_sub,h,sub_self])))

def CentralConclusion : Prop :=
  ∀ {D H : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (x : CentralData D H),
    CentralCompressionAnalyticInput x → 0 ≤ x.C → 0 < x.d → x.d ≤ x.V →
    x.compression ≤ x.C * (1+x.C) * x.S ∧
    x.traceCost ≤ x.C * x.d * (2 + log (x.V/x.d)/log 2)

theorem theorem_5_1_central_compression : CentralConclusion := by
  intro D H _ _ _ _ x h hc hd hv
  obtain ⟨_,mass,comp,_,level,remn,transfer⟩ := h
  constructor
  · exact comp.trans ((mul_le_mul_of_nonneg_left (add_le_add_right mass x.S) hc).trans_eq
      (by ring))
  · apply dyadic_trace_budget hc hd hv
    intro j
    refine (transfer j).trans ((add_le_add
      (Finset.sum_le_sum (s := Finset.range j) fun i _ => level i) (remn j)).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring

/-- Interval partial summation and the Euler convolution are separate
from the two number-theoretic inputs. A is the uniform progression cost,
B the constant in both tail bounds. W absorbs logarithms and bad factors. -/
def PeelTransfer (N Y : ℕ) (J : Finset ℕ) (main W σ : ℝ) : Prop :=
  ∀ A B : ℝ,
  (∀ q c l u : ℕ, 1 ≤ q → q ≤ N → Nat.Coprime c q → l ≤ u → u ≤ N →
    |progressionMass q c u - progressionMass q c l -
      ((u : ℝ) - l) / Nat.totient q| ≤ A) →
  (∀ j T : ℕ, j ≤ 1 → 1 ≤ T →
    |∑' n, muMoment j (T+1+n)| ≤ B * (T : ℝ)^(-σ)) →
  let m := W * (Y*A/N + B*(Y:ℝ)^(-σ))
  let d := W * ((Y:ℝ)^2/N + B*(Y:ℝ)^(-σ))
  let Λ : ℕ → ℝ := ArithmeticFunction.vonMangoldt
  |reflected N J (shortDiv Y) Λ - main| ≤ m ∧
  |reflected N J Λ (shortDiv Y) - main| ≤ m ∧
  |reflected N J (shortDiv Y) (shortDiv Y) - main| ≤ d

def IntervalConclusion : Prop :=
  ∀ C σ : ℝ, ShortDivisorAnalyticInput C σ →
  ∀ N Y : ℕ, 4 ≤ N → ∀ J : Finset ℕ, ∀ main W : ℝ, PeelTransfer N Y J main W σ →
  let A := C * sqrt N * (log N)^2
  let Λ : ℕ → ℝ := ArithmeticFunction.vonMangoldt
  |main - reflected N J Λ Λ + reflected N J (longDiv Y) (longDiv Y)| ≤
    W * (2*Y*A/N + (Y:ℝ)^2/N + 3*C*(Y:ℝ)^(-σ))

theorem peel_interval : IntervalConclusion := by
  intro C σ h N Y hn J main W transfer A Λ
  obtain ⟨ap,tail⟩ := h
  obtain ⟨u,v,w⟩ := transfer A C (fun q c l r => ap N q c l r hn) (by
    intro j T hj ht
    obtain ⟨t,hs,hu⟩ := tail j T hj ht
    rwa [hs.tsum_eq])
  rw [tail_square]
  change |main - reflected N J Λ Λ + (reflected N J Λ Λ - reflected N J (shortDiv Y) Λ -
    reflected N J Λ (shortDiv Y) + reflected N J (shortDiv Y) (shortDiv Y))| ≤ _
  rw [abs_le] at u v w ⊢
  unfold Λ
  constructor
  · linear_combination u.2 + v.2 + w.1
  · linear_combination u.1 + v.1 + w.2

/-- A single trace budget for the three approximations. The interval
index can include all endpoint conventions. The additional discrepancies
pay for nonunits, proper powers and the centering term. -/
structure PeelFamily (ι : Type) where
  N : ℕ
  Y : ℕ
  W : ℝ
  loss : ℝ
  J : ι → Finset ℕ
  main : ι → ℝ
  mass : ι → ℝ
  rho : ι → ℝ
  traceSum : ℝ

def PeelTraceConclusion : Prop :=
  ∀ {ι : Type} (x : PeelFamily ι) (C σ δ : ℝ), ShortDivisorAnalyticInput C σ →
    4 ≤ x.N → 0 ≤ x.W → 0 ≤ x.loss → 0 ≤ C → 0 < δ →
    0 < σ → 1/2 - δ/2 ≤ σ → σ ≤ 1/2 →
    (x.N : ℝ) ^ (1/3-δ/4) ≤ x.Y → (x.Y : ℝ) ≤ (x.N : ℝ) ^ (1/3 : ℝ) →
    x.loss * x.W * (2*C*(log x.N)^2 + 1 + 3*C) ≤ (x.N : ℝ)^(δ/2) →
    (∀ i, PeelTransfer x.N x.Y (x.J i) (x.main i) x.W σ) →
    let Λ : ℕ → ℝ := ArithmeticFunction.vonMangoldt
    let b := x.W * ((x.Y:ℝ)^2/x.N + C*(x.Y:ℝ)^(-σ))
    let a i := reflected x.N (x.J i) (longDiv x.Y) (longDiv x.Y)
    let p i := reflected x.N (x.J i) (longDiv x.Y) primeWeight
    (∀ i, |x.mass i - reflected x.N (x.J i) Λ Λ| ≤ b) →
    (∀ i, |reflected x.N (x.J i) Λ primeWeight - reflected x.N (x.J i) Λ Λ| ≤ b) →
    (∀ i, |reflected x.N (x.J i) (shortDiv x.Y) primeWeight - x.main i| ≤
      x.W * (x.Y * (C * sqrt x.N * (log x.N)^2) / x.N + C*(x.Y:ℝ)^(-σ))) →
    (∀ i, |x.rho i - p i| ≤ b) →
    (∀ d : ℝ, (∀ i, ∀ t ∈ ({a i, p i, x.rho i} : Finset ℝ),
      |x.main i - x.mass i + t| ≤ d) → x.traceSum ≤ x.loss * d) →
    x.traceSum ≤ 5 * (x.N : ℝ)^(-1/6+δ)

theorem peeling_trace_reduction : PeelTraceConclusion := by
  intro ι x C σ δ h hn hw hl hc hd hs hs' hs'' hy hy' cost transfer Λ b a p units powers short center lift
  let A := C * sqrt x.N * (log x.N)^2
  let B := 2*x.Y*A/x.N + (x.Y:ℝ)^2/x.N + 3*C*(x.Y:ℝ)^(-σ)
  have hn' : (1:ℝ) ≤ x.N := by exact_mod_cast (show 1 ≤ x.N by omega)
  have hb : b ≤ x.W * B := by
    apply mul_le_mul_of_nonneg_left _ hw
    unfold B A
    have h₁ : 0 ≤ 2*x.Y*(C*sqrt x.N*(log x.N)^2)/x.N := by positivity
    have h₂ : 0 ≤ C*(x.Y:ℝ)^(-σ) := by positivity
    linarith
  have hbp : 0 ≤ b := by unfold b; positivity
  have base := peeling_power_bound hn' (mul_nonneg hl hw) hc hd hs hs' hs'' hy hy' cost
  calc
    _ ≤ x.loss * (5 * (x.W * B)) := by
      apply lift
      intro i t ht
      have sq : |x.main i - reflected x.N (x.J i) Λ Λ + a i| ≤ x.W * B :=
        peel_interval C σ h x.N x.Y hn (x.J i) _ _ (transfer i)
      have h₁ := units i
      have h₂ := powers i
      have h₄ := short i
      have h₅ : x.W * (x.Y*A/x.N + C*(x.Y:ℝ)^(-σ)) ≤ x.W * B := by
        apply mul_le_mul_of_nonneg_left _ hw
        unfold B
        have h₆ : 0 ≤ (x.Y:ℝ)*A/x.N := by unfold A; positivity
        have h₇ : 0 ≤ (x.Y:ℝ)^2/x.N := by positivity
        have h₈ : 0 ≤ C*(x.Y:ℝ)^(-σ) := by positivity
        linear_combination h₆ + h₇ + 2 * h₈
      have prime : p i = reflected x.N (x.J i) Λ primeWeight -
          reflected x.N (x.J i) (shortDiv x.Y) primeWeight := tail_prime _ _ _
      have h₉ := h₄.trans h₅
      have h₃ := center i
      rw [abs_le] at sq h₁ h₂ h₃ h₉ ⊢
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> constructor <;> linarith
    _ = 5 * (x.loss * x.W * B) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left base (by norm_num)

def PeelingConclusion := IntervalConclusion ∧ PeelTraceConclusion

theorem theorem_6_1_short_divisor_peeling : PeelingConclusion :=
  ⟨peel_interval, peeling_trace_reduction⟩

theorem formula_negligible (A : ℝ) {C ε : ℝ} (hc : 0 < C) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C * (log n)^2 / sqrt n ≤ ε * (log n)^(-A) := by
  have h := (isLittleO_log_rpow_rpow_atTop (2+A) (by norm_num : (0:ℝ) < 1/2)).bound
    (div_pos he hc)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_ge_atTop 2] with n hn hn'
  have hp : 1 < (n : ℝ) := by exact_mod_cast hn'
  have hl := log_pos hp
  have hn₀ : 0 < (n : ℝ) := by linarith
  change ‖(log n) ^ (2+A)‖ ≤ ε/C * ‖(n:ℝ) ^ (1/2:ℝ)‖ at hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    ← sqrt_eq_rpow, rpow_add hl, rpow_two] at hn
  rw [rpow_neg hl.le]
  field_simp at hn ⊢
  exact hn

def DirectionalConclusion : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (x : TruncationData H), ZeroSumTruncationInput x → 0 < x.C →
    (∀ n, (4 ≤ n ∧ Even n) → 0 < x.S n ∧
      (∀ i, ‖x.atom n i‖ ≤ x.C * (log n)^2 / (n * x.S n)) ∧
      ∃ v, ‖v‖ = 1 ∧ x.cut n v = x.top n • v) →
    ∀ᶠ n : ℕ in atTop, (4 ≤ n ∧ Even n) → (log n)^(-x.A) < x.top n →
      (log n)^(-x.A)/2 < x.primeTop n ∧
      n * x.S n / (2*x.C * (log n)^(x.A+2)) ≤ (x.K n : ℝ)

theorem theorem_7_1_directional_threshold : DirectionalConclusion := by
  intro H _ _ x h hc data
  obtain ⟨full,tails,weyl⟩ := h
  filter_upwards [full, tails (1/4) (by norm_num),
    formula_negligible x.A hc (show (0:ℝ) < 1/4 by norm_num), eventually_ge_atTop 2]
    with n hf ht hn hn'
  intro act test
  obtain ⟨hs,ha,v,hv,ev⟩ := data n act
  let τ := (log n)^(-x.A)
  have hp : 1 < (n:ℝ) := by exact_mod_cast hn'
  have hl := log_pos hp
  have hn₀ : 0 < (n:ℝ) := by linarith
  have hpτ : 0 < τ := by unfold τ; positivity
  have err : ‖x.cut n - ∑ i, x.atom n i‖ ≤ τ/2 := by
    have h₁ := dist_triangle (x.cut n) (x.band n) (x.high n)
    have h₂ := dist_triangle (x.cut n) (x.high n) (x.full n)
    have h₃ := dist_triangle (x.cut n) (x.full n) (∑ i, x.atom n i)
    simp only [dist_eq_norm] at h₁ h₂ h₃
    unfold τ
    linarith [hf act,ht act]
  constructor
  · have := (abs_le.mp (weyl n act)).2.trans err
    unfold τ at this
    linarith
  · have hcount := (weyl_count (x.atom n) (x.cut n) (by positivity) ha err
      (show τ/2 < τ by linarith) test v hv ev).2
    refine le_trans (le_of_eq ?_) hcount
    unfold τ
    rw [rpow_add hl, rpow_two, rpow_neg hl.le]
    field_simp
    ring

theorem all_six_corollaries :
    StripConclusion ∧ ConductorConclusion ∧ BetaConclusion ∧ CentralConclusion ∧
      PeelingConclusion ∧ DirectionalConclusion :=
  ⟨theorem_2_1_shifted_strip, theorem_3_1_two_conductor, theorem_4_1_beta_spectrum,
    theorem_5_1_central_compression, theorem_6_1_short_divisor_peeling,
    theorem_7_1_directional_threshold⟩

end
