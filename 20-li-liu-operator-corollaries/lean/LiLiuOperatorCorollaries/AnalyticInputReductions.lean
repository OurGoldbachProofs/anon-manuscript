import LiLiuOperatorCorollaries.CommunityInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

section
/- The local explicit formula and diagonal subtraction give the first
majorant. Selberg gives the second. Transfer the two bounds through
the common boundary weight, then apply the row and column estimate. -/
variable (x : StripData) (raw : ℕ → ℝ)
  (riesz : 1 ≤ x.C * x.Q ∧ x.Q ≤ x.C) (hc : 0 < x.C)
  (inversion : x.gram + x.mass = x.diagonal ∧ x.model + x.main = 0)
  (weight : ∀ i, |x.block i| ≤ |raw i| * Real.exp (-x.a * x.offset i))
  (explicitFormula : ∀ i, |raw i| ≤ x.C * x.L^2)
  (sieve : ∀ i, |raw i| ≤ x.C * x.S * Real.exp (x.offset i / 2))
  (schur : ∀ B : ℝ, x.S ≤ B → (∀ i, |x.block i| / x.C ≤ B) →
    let H := x.C * B * (1 + min x.L (1/2-x.a)⁻¹)
    x.op ≤ H ∧ x.traceCost ≤ x.L * H)
include riesz hc inversion weight explicitFormula sieve schur

local notation "ShiftedStripAnalyticInput" => _root_.ShiftedStripAnalyticInput x

theorem proved_ShiftedStripAnalyticInput : ShiftedStripAnalyticInput := by
  refine ⟨⟨(div_le_iff₀ hc).2 (by rw [mul_comm]; exact riesz.1), riesz.2⟩,
    ⟨by linarith [inversion.1], by linarith [inversion.2]⟩, ?_, ?_, ?_⟩
  · intro i
    calc
      |x.block i| ≤ |raw i| * Real.exp (-x.a * x.offset i) := weight i
      _ ≤ x.C * x.L ^ 2 * Real.exp (-x.a * x.offset i) :=
        mul_le_mul_of_nonneg_right (explicitFormula i) (Real.exp_nonneg _)
  · intro i
    calc
      |x.block i| ≤ |raw i| * Real.exp (-x.a * x.offset i) := weight i
      _ ≤ (x.C * x.S * Real.exp (x.offset i / 2)) * Real.exp (-x.a * x.offset i) :=
        mul_le_mul_of_nonneg_right (sieve i) (Real.exp_nonneg _)
      _ = x.C * x.S * (Real.exp (x.offset i / 2) * Real.exp (-x.a * x.offset i)) := by ring
      _ = x.C * x.S * Real.exp ((1 / 2 - x.a) * x.offset i) := by
        rw [← Real.exp_add]
        congr 2
        ring
  · intro B hB hblock
    exact schur B hB fun i => (div_le_iff₀ hc).2 (by rw [mul_comm]; exact hblock i)

end

section
/- Project the full mean onto odd characters. Extend the pairing
identity to operator equality and transfer the Fourier weight bound. -/
variable {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (x : ConductorData H G) (allMean : ℕ → ℤ → ℝ)
    (orth : ∀ q ∈ ({x.N, 2*x.N} : Finset ℕ), ∀ t : ℤ,
      allMean q t = if t % (q : ℤ) = 0 then 1 else 0)
    (odd : ∀ q ∈ ({x.N, 2*x.N} : Finset ℕ), ∀ n m : ℤ, IsCoprime n (q : ℤ) →
      IsCoprime m (q : ℤ) → x.avg q n m = allMean q (n-m) - allMean q (n+m))
    (pairing : ∀ v w, inner ℂ (x.restricted v) w =
      inner ℂ (x.T (ContinuousLinearMap.adjoint x.R v)) (ContinuousLinearMap.adjoint x.R w))
    (plancherel : ∀ B : ℝ, (∀ t : ℝ, Real.exp (2*x.α*t) + Real.exp (2*x.β*t) ≤
      B * (Real.exp (2*x.α₂*t) + Real.exp (2*x.β*t))) → ‖x.R‖^2 ≤ B)
include orth odd pairing plancherel

local notation "TwoConductorAnalyticInput" => _root_.TwoConductorAnalyticInput x

theorem proved_TwoConductorAnalyticInput : TwoConductorAnalyticInput := by
  refine ⟨?_, ?_, ?_⟩
  · intro q hq n m hn hm
    rw [odd q hq n m hn hm, orth q hq (n - m), orth q hq (n + m)]
  · ext v
    refine ext_inner_right ℂ fun w => ?_
    rw [pairing v w, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right]
  · intro B hB
    refine plancherel B fun t => ?_
    have hpos : 0 < Real.exp (2 * x.α₂ * t) + Real.exp (2 * x.β * t) := by positivity
    exact (div_le_iff₀ hpos).1 (hB t)

end

section
/- Sum the pole and regular majorants. Transfer the left block area
and use dense detection of the Fourier density. -/
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (x : BetaData H) (p r : Fin 4 → ℕ → ℝ)
    (regularity : ∀ i, IsSelfAdjoint (x.U i) ∧ Summable (p i) ∧ Summable (r i) ∧
      (∀ j, 0 ≤ x.σ i j ∧ x.σ i j ≤ ‖x.U i‖ ∧ x.σ i j ≤ p i j + r i j) ∧
      (∑' j, p i j) + (∑' j, r i j) ≤ x.C * ![x.L^2, x.L, x.S, x.S] i)
    (pole : ‖x.U 0‖ ≤ x.C * x.L) (hl : 0 < x.L)
    (area : x.c / x.L * (x.L^2)^2 ≤ ∑' j, x.σ 0 j ^ 2)
    (difference : x.c / x.L * x.L^2 ≤ ∑' j, x.σ 1 j ^ 2)
    (support : ∀ i h, x.U i h = 0 → Dense {t | x.density i h t = 0})
    (smooth : ∀ i h, Continuous (x.density i h))
    (total : ∀ i h, x.density i h = 0 → h = 0)
include regularity pole hl area difference support smooth total

local notation "BetaKernelAnalyticInput" => _root_.BetaKernelAnalyticInput x

theorem proved_BetaKernelAnalyticInput : BetaKernelAnalyticInput := by
  refine ⟨?_, pole, ?_, ?_, ?_, total⟩
  · intro i
    rcases regularity i with ⟨hsa, hp, hr, hbound, hsum⟩
    have hσ : Summable (x.σ i) :=
      Summable.of_nonneg_of_le (fun j => (hbound j).1) (fun j => (hbound j).2.2) (hp.add hr)
    refine ⟨hsa, hσ, fun j => ⟨(hbound j).1, (hbound j).2.1⟩, ?_⟩
    calc
      ∑' j, x.σ i j ≤ ∑' j, (p i j + r i j) :=
        hσ.tsum_le_tsum (fun j => (hbound j).2.2) (hp.add hr)
      _ = (∑' j, p i j) + (∑' j, r i j) := hp.tsum_add hr
      _ ≤ x.C * ![x.L ^ 2, x.L, x.S, x.S] i := hsum
  · have hL : x.L ≠ 0 := ne_of_gt hl
    have heq : x.c * x.L ^ 3 = x.c / x.L * (x.L ^ 2) ^ 2 := by
      field_simp [hL]
    linarith [heq, area]
  · have hL : x.L ≠ 0 := ne_of_gt hl
    have heq : x.c * x.L = x.c / x.L * x.L ^ 2 := by
      field_simp [hL]
    linarith [heq, difference]
  · intro i h hU
    exact Continuous.ext_on (support i h hU) (smooth i h) continuous_const fun t ht => ht

end

section
/- Combine the H₀¹ norm comparisons and the rank-two rectangle
estimate with the remaining diagonal squares. -/
variable {D H : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (x : CentralData D H)
    (hc : 0 ≤ x.C)
    (norms : ∀ v, ‖x.riesz v‖ ≤ x.C * ‖v‖ ∧ ‖v‖ ≤ x.C * ‖x.riesz v‖)
    (sieve : x.mass ≤ x.C * x.S) (atoms : x.compression ≤ x.C * (x.S + x.mass))
    (kernel : x.hs ≤ x.C * x.d)
    (cost : ℕ → ℕ → ℝ)
    (rectangles : ∀ j, x.level j ≤ ∑ k ∈ Finset.range (2^j), cost j k)
    (rankTwo : ∀ j k, cost j k ≤ x.C * x.d / 2^j)
    (squares : ∀ j, x.remainder j ≤ x.C * (x.V / 2^j))
    (transfer : ∀ j, x.traceCost ≤ (∑ i ∈ Finset.range j, x.level i) + x.remainder j)
include hc norms sieve atoms kernel rectangles rankTwo squares transfer

local notation "CentralCompressionAnalyticInput" => _root_.CentralCompressionAnalyticInput x

theorem proved_CentralCompressionAnalyticInput : CentralCompressionAnalyticInput := by
  refine ⟨⟨?_, ?_⟩, sieve, atoms, kernel, ?_, squares, transfer⟩
  · exact ContinuousLinearMap.opNorm_le_bound _ hc fun v => (norms v).1
  · refine ContinuousLinearMap.opNorm_le_bound _ hc fun w => ?_
    simpa [x.riesz.apply_symm_apply w] using (norms (x.riesz.symm w)).2
  · intro j
    calc
      x.level j ≤ ∑ k ∈ Finset.range (2 ^ j), cost j k := rectangles j
      _ ≤ ∑ _k ∈ Finset.range (2 ^ j), (x.C * x.d / 2 ^ j) :=
        Finset.sum_le_sum fun k _ => rankTwo j k
      _ = (2 : ℝ) ^ j * (x.C * x.d / 2 ^ j) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      _ = x.C * x.d := mul_div_cancel₀ _ (by positivity)

end

section
/- Use GRH at the two endpoints. Pass a uniform RH estimate on
finite Möbius tails to the ordinary convergent series. -/
variable (C σ : ℝ)
    (grh : ∀ N q c X : ℕ, 4 ≤ N → 1 ≤ q → q ≤ N → Nat.Coprime c q → X ≤ N →
      |progressionMass q c X - (X : ℝ) / Nat.totient q| ≤
        C * Real.sqrt N * (Real.log N)^2 / 2)
    (rh : ∀ j Y : ℕ, j ≤ 1 → 1 ≤ Y →
      Summable (fun n : ℕ => muMoment j (Y+1+n)) ∧
      ∀ k : ℕ, |∑ n ∈ Finset.range k, muMoment j (Y+1+n)| ≤ C * (Y : ℝ)^(-σ))
include grh rh

local notation "ShortDivisorAnalyticInput" => _root_.ShortDivisorAnalyticInput C σ

theorem proved_ShortDivisorAnalyticInput : ShortDivisorAnalyticInput := by
  refine ⟨?_, ?_⟩
  · intro N q c l u hN hq1 hqN hcop hlu huN
    have hu := grh N q c u hN hq1 hqN hcop huN
    have hl := grh N q c l hN hq1 hqN hcop (le_trans hlu huN)
    have hsplit :
        progressionMass q c u - progressionMass q c l - ((u : ℝ) - l) / Nat.totient q =
          (progressionMass q c u - (u : ℝ) / Nat.totient q) -
            (progressionMass q c l - (l : ℝ) / Nat.totient q) := by
      ring
    rw [hsplit]
    calc
      |(progressionMass q c u - (u : ℝ) / Nat.totient q) -
          (progressionMass q c l - (l : ℝ) / Nat.totient q)|
          ≤ |progressionMass q c u - (u : ℝ) / Nat.totient q| +
            |progressionMass q c l - (l : ℝ) / Nat.totient q| := abs_sub _ _
      _ ≤ C * Real.sqrt N * (Real.log N) ^ 2 / 2 +
            C * Real.sqrt N * (Real.log N) ^ 2 / 2 := add_le_add hu hl
      _ = C * Real.sqrt N * (Real.log N) ^ 2 := by ring
  · intro j Y hj hY
    rcases rh j Y hj hY with ⟨hsumm, hbound⟩
    refine ⟨∑' n : ℕ, muMoment j (Y + 1 + n), hsumm.hasSum, ?_⟩
    have htend :
        Filter.Tendsto (fun k => |∑ n ∈ Finset.range k, muMoment j (Y + 1 + n)|)
          Filter.atTop (nhds |∑' n : ℕ, muMoment j (Y + 1 + n)|) :=
      (continuous_abs.tendsto _).comp hsumm.hasSum.tendsto_sum_nat
    exact le_of_tendsto htend (Filter.Eventually.of_forall hbound)

end

section
/- Combine the three discarded ranges and compare the extremal
Rayleigh values by testing at the two maximizing vectors. -/
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (x : TruncationData H)
    (formula : ∀ᶠ n in Filter.atTop, (4 ≤ n ∧ Even n) →
      ‖x.full n - ∑ i, x.atom n i‖ ≤ x.C * (Real.log n)^2 / Real.sqrt n)
    (tails : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, (4 ≤ n ∧ Even n) →
      max ‖x.cut n - x.band n‖ (max ‖x.band n - x.high n‖ ‖x.high n - x.full n‖) ≤
      ε * (Real.log n)^(-x.A))
    (rayleigh : (H →L[ℝ] H) → H → ℝ)
    (lip : ∀ T U v, ‖v‖ = 1 → |rayleigh T v - rayleigh U v| ≤ ‖T - U‖)
    (maxima : ∀ n, (4 ≤ n ∧ Even n) →
      (∃ v, ‖v‖ = 1 ∧ rayleigh (x.cut n) v = x.top n) ∧
      (∃ v, ‖v‖ = 1 ∧ rayleigh (∑ i, x.atom n i) v = x.primeTop n) ∧
      ∀ v, ‖v‖ = 1 → rayleigh (x.cut n) v ≤ x.top n ∧
        rayleigh (∑ i, x.atom n i) v ≤ x.primeTop n)
include formula tails lip maxima

local notation "ZeroSumTruncationInput" => _root_.ZeroSumTruncationInput x

theorem proved_ZeroSumTruncationInput : ZeroSumTruncationInput := by
  refine ⟨formula, ?_, ?_⟩
  · intro ε hε
    filter_upwards [tails (ε / 3) (by positivity)] with n hn h4even
    have hmax := hn h4even
    have h1 : ‖x.cut n - x.band n‖ ≤ (ε / 3) * (Real.log n) ^ (-x.A) :=
      le_trans (le_max_left _ _) hmax
    have h2 : ‖x.band n - x.high n‖ ≤ (ε / 3) * (Real.log n) ^ (-x.A) :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hmax
    have h3 : ‖x.high n - x.full n‖ ≤ (ε / 3) * (Real.log n) ^ (-x.A) :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hmax
    linarith
  · intro n hn
    rcases maxima n hn with ⟨⟨v₁, hv₁, htop⟩, ⟨v₂, hv₂, hptop⟩, hmax⟩
    have hlip₁ := lip (x.cut n) (∑ i, x.atom n i) v₁ hv₁
    have hlip₂ := lip (x.cut n) (∑ i, x.atom n i) v₂ hv₂
    have hle₁ := (hmax v₁ hv₁).2
    have hle₂ := (hmax v₂ hv₂).1
    rw [abs_le]
    constructor
    · have h1 : -(rayleigh (x.cut n) v₂ - rayleigh (∑ i, x.atom n i) v₂) ≤
          ‖x.cut n - ∑ i, x.atom n i‖ :=
        le_trans (neg_le_abs _) hlip₂
      linarith
    · have h2 : rayleigh (x.cut n) v₁ - rayleigh (∑ i, x.atom n i) v₁ ≤
          ‖x.cut n - ∑ i, x.atom n i‖ :=
        le_trans (le_abs_self _) hlip₁
      linarith

end
