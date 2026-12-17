import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
Exact pure-Mathlib statements matching the 8 live parallel community tasks for Manuscript 06
published on `https://www.goldbach.tech` (`desk: goldbach`, `route_id: pascadi-spectral-sieve`):

1. `L-goldbach-ms06-rankin-selberg-diagonal-conv-and-adjoint-mean` (`points_base = 340`, harvest module `Conjectures.Goldbach.Ms06RankinSelbergDiagonalConvAndAdjointMean`)
2. `L-goldbach-ms06-short-scale-gram-duality-and-perron-ford-kernel` (`points_base = 480`, harvest module `Conjectures.Goldbach.Ms06ShortScaleGramDualityAndPerronFordKernel`)
3. `L-goldbach-ms06-smooth-mobius-inversion-and-local-totient-ratio` (`points_base = 280`, harvest module `Conjectures.Goldbach.Ms06SmoothMobiusInversionAndLocalTotientRatio`)
4. `L-goldbach-ms06-two-square-padic-correlation-factor-convergence` (`points_base = 360`, harvest module `Conjectures.Goldbach.Ms06TwoSquarePadicCorrelationFactorConvergence`)
5. `L-goldbach-ms06-shifted-omega-generating-factor-normalization` (`points_base = 320`, harvest module `Conjectures.Goldbach.Ms06ShiftedOmegaGeneratingFactorNormalization`)
6. `L-goldbach-ms06-level27-cm-eta-mod3-support-and-obstruction` (`points_base = 260`, harvest module `Conjectures.Goldbach.Ms06Level27CmEtaMod3SupportAndObstruction`)
7. `L-goldbach-ms06-piltz-argument-submult-and-adjoint-ap-majorant` (`points_base = 260`, harvest module `Conjectures.Goldbach.Ms06PiltzArgumentSubmultAndAdjointApMajorant`)
8. `L-goldbach-ms06-saito-kurokawa-spin-three-halves-asymptotic` (`points_base = 320`, harvest module `Conjectures.Goldbach.Ms06SaitoKurokawaSpinThreeHalvesAsymptotic`)

Every `Task0XStmt` definition below matches the published JSON `statement` string character-for-character
with zero `open` tokens, enabling drop-in replacement upon community proof harvest.
-/

namespace RankinSelbergSquareElliott.Community

noncomputable section

/-- Exact statement of `L-goldbach-ms06-rankin-selberg-diagonal-conv-and-adjoint-mean` (`Rankin–Selberg Square Convolution F = 1 * A * h_sq, Piltz Bounds and Sato–Tate Adjoint Prime Mean 3*sqrt(3)/(2*pi)`).
Live URL: `https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-ms06-rankin-selberg-diagonal-conv-and-adjoint-mean`
Upstream community module: `Conjectures.Goldbach.Ms06RankinSelbergDiagonalConvAndAdjointMean`. -/
def Task01Stmt : Prop :=
  letI := Classical.propDecidable;
  (∀ (lam : ℕ → ℂ) (F A : ℕ → ℝ) (alpha beta : ℕ → ℂ),
    lam 1 = 1 → A 1 = 1 →
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Nat.Coprime m n →
      lam (m * n) = lam m * lam n ∧ A (m * n) = A m * A n) →
    (∀ p : ℕ, p.Prime → ‖alpha p‖ = 1 ∧ ‖beta p‖ = 1) →
    (∀ p r : ℕ, p.Prime → 1 ≤ r →
      lam (p ^ r) = (Finset.Icc 0 r).sum (fun j => (alpha p) ^ j * (beta p) ^ (r - j)) ∧
      A (p ^ r) =
        ((Finset.Icc 0 r).sum (fun i =>
          (Finset.Icc 0 (r - i)).sum (fun j =>
            (alpha p * star (beta p)) ^ i * (beta p * star (alpha p)) ^ j))).re) →
    (∀ n : ℕ, 1 ≤ n → F n = ‖lam n‖ ^ 2) →
    let h_sq : ℕ → ℝ := fun d =>
      if ∃ m : ℕ, m * m = d then (ArithmeticFunction.moebius (Nat.sqrt d) : ℝ) else 0
    let d_piltz : ℕ → ℕ → ℕ := fun k n =>
      ((Finset.univ : Finset (Fin k → Finset.Icc 1 n)).filter
        (fun f => Finset.prod Finset.univ (fun i : Fin k => ((f i : Finset.Icc 1 n) : ℕ)) = n)).card
    ∀ n : ℕ, 1 ≤ n →
      (Nat.divisors n).sum (fun d => ((Nat.divisors (n / d)).sum A) * h_sq d) = F n ∧
      |A n| ≤ (d_piltz 3 n : ℝ) ∧
      F n ≤ (d_piltz 4 n : ℝ)) ∧
  ((2 / Real.pi) *
    intervalIntegral (fun t : ℝ => |4 * (Real.cos t) ^ 2 - 1| * (Real.sin t) ^ 2)
      0 Real.pi MeasureTheory.volume =
    3 * Real.sqrt 3 / (2 * Real.pi))

/-- Named alias for `Task01Stmt` (`L-goldbach-ms06-rankin-selberg-diagonal-conv-and-adjoint-mean`). -/
abbrev CommunityRankinSelbergDiagonalConvAndAdjointMeanStmt : Prop := Task01Stmt

/-- Exact statement of `L-goldbach-ms06-short-scale-gram-duality-and-perron-ford-kernel` (`Short-Scale Dirichlet Polynomial Gram Duality and Sub-Exponential Perron–Ford Kernel Decay`).
Live URL: `https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-ms06-short-scale-gram-duality-and-perron-ford-kernel`
Upstream community module: `Conjectures.Goldbach.Ms06ShortScaleGramDualityAndPerronFordKernel`. -/
def Task02Stmt : Prop :=
  letI := Classical.propDecidable;
  (∀ (W : ℕ) (T_set : Finset ℝ) (R_max : ℝ) (c : ℕ → ℂ),
    1 ≤ W → 0 ≤ R_max →
    let I_W : Finset ℕ := Finset.Ioc W (2 * W)
    (∀ t ∈ T_set,
      T_set.sum (fun t' =>
        (1 / (W : ℝ)) *
          ‖I_W.sum (fun n =>
            Complex.exp ((((t - t') * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I))‖) ≤ R_max) →
    T_set.sum (fun t =>
      ‖(1 / (W : ℂ)) *
        I_W.sum (fun n =>
          c n * Complex.exp (((t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I))‖ ^ 2) ≤
      (R_max / (W : ℝ)) * (I_W.sum (fun n => ‖c n‖ ^ 2))) ∧
  (∃ (c2 C_g : ℝ), 0 < c2 ∧ 0 < C_g ∧
    Filter.Eventually (fun x : ℝ =>
      let L : ℝ := Real.log x
      ∀ (W : ℕ) (v : ℝ),
        (1 / 2 : ℝ) * Real.exp (L ^ (98 / 100 : ℝ)) ≤ (W : ℝ) →
        (W : ℝ) ≤ 2 * x → 1 ≤ |v| → |v| ≤ x ^ 3 →
        (1 / (W : ℝ)) *
          ‖(Finset.Ioc W (2 * W)).sum (fun n =>
            Complex.exp (((v * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I))‖ ≤
          C_g * (1 / |v| + Real.exp (- c2 * (L ^ (94 / 100 : ℝ)))))
      Filter.atTop)

/-- Named alias for `Task02Stmt` (`L-goldbach-ms06-short-scale-gram-duality-and-perron-ford-kernel`). -/
abbrev CommunityShortScaleGramDualityAndPerronFordKernelStmt : Prop := Task02Stmt

/-- Exact statement of `L-goldbach-ms06-smooth-mobius-inversion-and-local-totient-ratio` (`Smooth-Part Möbius Divisor Truncation Identity and Local Rankin–Selberg Totient Density Ratio Bound`).
Live URL: `https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-ms06-smooth-mobius-inversion-and-local-totient-ratio`
Upstream community module: `Conjectures.Goldbach.Ms06SmoothMobiusInversionAndLocalTotientRatio`. -/
def Task03Stmt : Prop :=
  letI := Classical.propDecidable;
  (∀ (F : ℕ → ℝ) (u n : ℕ),
    1 ≤ n →
    let b : ℕ → ℝ := fun d =>
      (Nat.divisors d).sum (fun k => F k * (ArithmeticFunction.moebius (d / k) : ℝ))
    let s_u : ℕ := (n.primeFactors.filter (fun p => p ≤ u)).prod (fun p => p ^ (n.factorization p))
    (((Nat.divisors n).filter (fun d => ∀ p ∈ d.primeFactors, p ≤ u)).sum b) = F s_u) ∧
  (∀ (p : ℕ) (F_pow : ℕ → ℝ),
    p.Prime →
    F_pow 0 = 1 →
    (∀ j : ℕ, 0 ≤ F_pow j ∧ F_pow j ≤ (((j + 1 : ℕ) : ℝ) ^ 2)) →
    let D_p : ℝ :=
      (1 - 1 / (p : ℝ)) * (∑' j : ℕ, F_pow j * ((p : ℝ) ^ (- (j : ℤ))))
    let B_p : ℝ :=
      ∑' i : ℕ,
        if 1 ≤ i then (F_pow i - F_pow (i - 1)) / (Nat.totient (p ^ i) : ℝ) else 0
    0 < D_p ∧
    B_p = (D_p - 1) / (1 - 1 / (p : ℝ)) ∧
    |(1 + B_p) / D_p - 1| ≤ 24 / ((p : ℝ) ^ 2))

/-- Named alias for `Task03Stmt` (`L-goldbach-ms06-smooth-mobius-inversion-and-local-totient-ratio`). -/
abbrev CommunitySmoothMobiusInversionAndLocalTotientRatioStmt : Prop := Task03Stmt

/-- Exact statement of `L-goldbach-ms06-two-square-padic-correlation-factor-convergence` (`Two-Newform Shifted p-Adic Haar Valuation Factor Identity and Euler Product Convergence Bound`).
Live URL: `https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-ms06-two-square-padic-correlation-factor-convergence`
Upstream community module: `Conjectures.Goldbach.Ms06TwoSquarePadicCorrelationFactorConvergence`. -/
def Task04Stmt : Prop :=
  letI := Classical.propDecidable;
  ∀ (p h : ℕ) (F_p G_p : ℕ → ℝ),
    p.Prime → 1 ≤ h →
    F_p 0 = 1 → G_p 0 = 1 →
    (∀ j : ℕ, 0 ≤ F_p j ∧ F_p j ≤ (((j + 1 : ℕ) : ℝ) ^ 2)) →
    (∀ j : ℕ, 0 ≤ G_p j ∧ G_p j ≤ (((j + 1 : ℕ) : ℝ) ^ 2)) →
    let eh : ℕ := h.factorization p
    let bF : ℕ → ℝ := fun i => if i = 0 then 1 else F_p i - F_p (i - 1)
    let bG : ℕ → ℝ := fun j => if j = 0 then 1 else G_p j - G_p (j - 1)
    let DpF : ℝ := (1 - 1 / (p : ℝ)) * (∑' j : ℕ, F_p j * ((p : ℝ) ^ (- (j : ℤ))))
    let DpG : ℝ := (1 - 1 / (p : ℝ)) * (∑' j : ℕ, G_p j * ((p : ℝ) ^ (- (j : ℤ))))
    let J_div : ℝ :=
      ∑' i : ℕ, ∑' j : ℕ,
        if min i j ≤ eh then bF i * bG j * ((p : ℝ) ^ (- (max i j : ℤ))) else 0
    let J_haar : ℝ :=
      ((Finset.range eh).sum (fun u =>
        F_p u * G_p u * (1 - 1 / (p : ℝ)) * ((p : ℝ) ^ (- (u : ℤ))))) +
      (∑' u : ℕ, if eh < u then
        (F_p u * G_p eh + F_p eh * G_p u) * (1 - 1 / (p : ℝ)) * ((p : ℝ) ^ (- (u : ℤ)))
       else 0) +
      F_p eh * G_p eh * (1 - 2 / (p : ℝ)) * ((p : ℝ) ^ (- (eh : ℤ)))
    J_div = J_haar ∧
    (¬ (p ∣ h) →
      J_div = DpF + DpG - 1 ∧
      J_div / (DpF * DpG) - 1 = - ((DpF - 1) * (DpG - 1)) / (DpF * DpG) ∧
      |J_div / (DpF * DpG) - 1| ≤ 9 / ((p : ℝ) ^ 2))

/-- Named alias for `Task04Stmt` (`L-goldbach-ms06-two-square-padic-correlation-factor-convergence`). -/
abbrev CommunityTwoSquarePadicCorrelationFactorConvergenceStmt : Prop := Task04Stmt

/-- Exact statement of `L-goldbach-ms06-shifted-omega-generating-factor-normalization` (`h-Supported Totient Quotient Identity and Shifted Additive Generating-Function Normalization H_w(1) = c_F`).
Live URL: `https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-ms06-shifted-omega-generating-factor-normalization`
Upstream community module: `Conjectures.Goldbach.Ms06ShiftedOmegaGeneratingFactorNormalization`. -/
def Task05Stmt : Prop :=
  letI := Classical.propDecidable;
  ∀ (h w : ℕ) (F : ℕ → ℝ) (c_F : ℝ),
    1 ≤ h → (∀ p ∈ h.primeFactors, p ≤ w) →
    F 1 = 1 →
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Nat.Coprime m n → F (m * n) = F m * F n) →
    (∀ p j : ℕ, p.Prime → 0 ≤ F (p ^ j) ∧ F (p ^ j) ≤ (((j + 1 : ℕ) : ℝ) ^ 2)) →
    let b : ℕ → ℝ := fun d =>
      (Nat.divisors d).sum (fun k => F k * (ArithmeticFunction.moebius (d / k) : ℝ))
    let D_p : ℕ → ℝ := fun p =>
      (1 - 1 / (p : ℝ)) * (∑' j : ℕ, F (p ^ j) * ((p : ℝ) ^ (- (j : ℤ))))
    let B_p : ℕ → ℝ := fun p => (D_p p - 1) / (1 - 1 / (p : ℝ))
    let C_Fw : ℝ := c_F * ((Nat.primesLE w).prod (fun p => 1 / D_p p))
    let term_h : ℕ → ℝ := fun d0 =>
      if 1 ≤ d0 ∧ (∀ p ∈ d0.primeFactors, p ∣ h) then
        let j : ℕ := Nat.gcd h d0
        let q : ℕ := d0 / j
        (b d0 / (((j * Nat.totient q : ℕ) : ℝ))) *
          (q.primeFactors.prod (fun p => 1 - 1 / (p : ℝ)))
      else 0
    (∀ d0 : ℕ, 1 ≤ d0 →
      let j : ℕ := Nat.gcd h d0
      let q : ℕ := d0 / j
      (q.primeFactors.prod (fun p => 1 - 1 / (p : ℝ))) / (((j * Nat.totient q : ℕ) : ℝ)) =
        1 / (d0 : ℝ)) ∧
    Summable (fun d0 : ℕ => |term_h d0|) ∧
    C_Fw *
      (((Nat.primesLE w).filter (fun p => ¬ (p ∣ h))).prod
        (fun p => 1 + B_p p * (1 - 1 / (p : ℝ)))) *
      (∑' d0 : ℕ, term_h d0) = c_F

/-- Named alias for `Task05Stmt` (`L-goldbach-ms06-shifted-omega-generating-factor-normalization`). -/
abbrev CommunityShiftedOmegaGeneratingFactorNormalizationStmt : Prop := Task05Stmt

/-- Exact statement of `L-goldbach-ms06-level27-cm-eta-mod3-support-and-obstruction` (`Level-27 CM Eta-Quotient Mod-3 Support Obstruction and Shifted Character Alignment`).
Live URL: `https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-ms06-level27-cm-eta-mod3-support-and-obstruction`
Upstream community module: `Conjectures.Goldbach.Ms06Level27CmEtaMod3SupportAndObstruction`. -/
def Task06Stmt : Prop :=
  letI := Classical.propDecidable;
  let P_eta : ℕ → Polynomial ℤ := fun N =>
    Polynomial.X *
      ((Finset.Icc 1 N).prod (fun m =>
        ((1 - Polynomial.X ^ (3 * m)) ^ 2) * ((1 - Polynomial.X ^ (9 * m)) ^ 2)))
  let a_cm : ℕ → ℤ := fun n => (P_eta n).coeff n
  let F_cm : ℕ → ℝ := fun n => ((a_cm n : ℝ) ^ 2)
  let chi3 : ℕ → ℝ := fun n =>
    if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0
  a_cm 1 = 1 ∧
  (∀ n : ℕ, n % 3 ≠ 1 → a_cm n = 0) ∧
  (∀ X : ℕ, (Finset.Icc (1 : ℕ) X).sum (fun n : ℕ => F_cm n * chi3 (n + 3)) =
    (Finset.Icc (1 : ℕ) X).sum F_cm) ∧
  (∀ (d X : ℕ), 1 ≤ d → 1 ≤ X →
    |((Finset.Icc (1 : ℕ) X).sum (fun n : ℕ => if d ∣ n then chi3 (n + 3) else 0))| ≤ 1)

/-- Named alias for `Task06Stmt` (`L-goldbach-ms06-level27-cm-eta-mod3-support-and-obstruction`). -/
abbrev CommunityLevel27CmEtaMod3SupportAndObstructionStmt : Prop := Task06Stmt

/-- Exact statement of `L-goldbach-ms06-piltz-argument-submult-and-adjoint-ap-majorant` (`Piltz Divisor Argument Submultiplicativity d_k(ab) <= d_k(a)d_k(b) and Non-Coprime Adjoint AP Majorant Factorization`).
Live URL: `https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-ms06-piltz-argument-submult-and-adjoint-ap-majorant`
Upstream community module: `Conjectures.Goldbach.Ms06PiltzArgumentSubmultAndAdjointApMajorant`. -/
def Task07Stmt : Prop :=
  letI := Classical.propDecidable;
  let d_piltz : ℕ → ℕ → ℕ := fun k n =>
    ((Finset.univ : Finset (Fin k → Finset.Icc 1 n)).filter
      (fun f => Finset.prod Finset.univ (fun i : Fin k => ((f i : Finset.Icc 1 n) : ℕ)) = n)).card
  (∀ (k a b : ℕ), 1 ≤ k → 1 ≤ a → 1 ≤ b →
    d_piltz k (a * b) ≤ d_piltz k a * d_piltz k b) ∧
  (∀ (A : ℕ → ℝ) (d : ℕ),
    1 ≤ d → A 1 = 1 →
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Nat.Coprime m n → A (m * n) = A m * A n) →
    (∀ n : ℕ, 1 ≤ n → |A n| ≤ (d_piltz 3 n : ℝ)) →
    let f_d : ℕ → ℝ := fun m =>
      let m0 : ℕ := (m.primeFactors.filter (fun p => p ∣ d)).prod (fun p => p ^ (m.factorization p))
      let m1 : ℕ := m / m0
      (d_piltz 3 m0 : ℝ) * |A m1|
    f_d 1 = 1 ∧
    (∀ u v : ℕ, 1 ≤ u → 1 ≤ v → Nat.Coprime u v → f_d (u * v) = f_d u * f_d v) ∧
    (∀ m : ℕ, 1 ≤ m → 0 ≤ f_d m ∧ f_d m ≤ (d_piltz 3 m : ℝ)) ∧
    (∀ m : ℕ, 1 ≤ m → |A (d * m)| ≤ (d_piltz 3 d : ℝ) * f_d m))

/-- Named alias for `Task07Stmt` (`L-goldbach-ms06-piltz-argument-submult-and-adjoint-ap-majorant`). -/
abbrev CommunityPiltzArgumentSubmultAndAdjointApMajorantStmt : Prop := Task07Stmt

/-- Exact statement of `L-goldbach-ms06-saito-kurokawa-spin-three-halves-asymptotic` (`Saito–Kurokawa Spin Convolution X^(3/2) Asymptotic Limit Law`).
Live URL: `https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-ms06-saito-kurokawa-spin-three-halves-asymptotic`
Upstream community module: `Conjectures.Goldbach.Ms06SaitoKurokawaSpinThreeHalvesAsymptotic`. -/
def Task08Stmt : Prop :=
  letI := Classical.propDecidable;
  ∀ (c : ℕ → ℝ),
    Summable (fun m : ℕ => if 1 ≤ m then |c m| / ((m : ℝ) ^ (3 / 2 : ℝ)) else 0) →
    let b_S : ℕ → ℝ := fun n =>
      (Nat.divisors n).sum (fun m => c m * Real.sqrt (((n / m : ℕ) : ℝ)))
    Filter.Tendsto
      (fun X : ℕ => ((X : ℝ) ^ (- (3 / 2 : ℝ))) * ((Finset.Icc (1 : ℕ) X).sum b_S))
      Filter.atTop
      (nhds ((2 / 3 : ℝ) *
        (∑' m : ℕ, if 1 ≤ m then c m / ((m : ℝ) ^ (3 / 2 : ℝ)) else 0)))

/-- Named alias for `Task08Stmt` (`L-goldbach-ms06-saito-kurokawa-spin-three-halves-asymptotic`). -/
abbrev CommunitySaitoKurokawaSpinThreeHalvesAsymptoticStmt : Prop := Task08Stmt

end
end RankinSelbergSquareElliott.Community
