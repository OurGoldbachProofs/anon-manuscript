import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
Exact pure-Mathlib statements matching the 8 live parallel community tasks for Manuscript 04
published on `https://www.goldbach.tech` (`desk: goldbach`, `route_id: pascadi-spectral-sieve`):

1. `L-goldbach-ms04-boolean-finite-difference-and-factorial-tv-bound` (`points_base = 300`, harvest module `Conjectures.Goldbach.Ms04BooleanFiniteDifferenceAndFactorialTvBound`)
2. `L-goldbach-ms04-adjacent-valuation-charfun-gaussian-envelope` (`points_base = 320`, harvest module `Conjectures.Goldbach.Ms04AdjacentValuationCharfunGaussianEnvelope`)
3. `L-goldbach-ms04-multiscale-dyadic-budget-and-stopping-witness` (`points_base = 280`, harvest module `Conjectures.Goldbach.Ms04MultiscaleDyadicBudgetAndStoppingWitness`)
4. `L-goldbach-ms04-shifted-archimedean-bessel-shear-profile` (`points_base = 480`, harvest module `Conjectures.Goldbach.Ms04ShiftedArchimedeanBesselShearProfile`)
5. `L-goldbach-ms04-gaussian-unit-compatibility-and-modp-conic` (`points_base = 280`, harvest module `Conjectures.Goldbach.Ms04GaussianUnitCompatibilityAndModpConic`)
6. `L-goldbach-ms04-shifted-gaussian-prime-squarefree-euler-law` (`points_base = 480`, harvest module `Conjectures.Goldbach.Ms04ShiftedGaussianPrimeSquarefreeEulerLaw`)
7. `L-goldbach-ms04-polar-cylinder-archimedean-hybrid-large-sieve` (`points_base = 480`, harvest module `Conjectures.Goldbach.Ms04PolarCylinderArchimedeanHybridLargeSieve`)
8. `L-goldbach-ms04-band-hit-2k-moment-and-minor-arc-phase-bound` (`points_base = 300`, harvest module `Conjectures.Goldbach.Ms04BandHit2kMomentAndMinorArcPhaseBound`)

Every `Task0XStmt` definition below matches the published JSON `statement` string character-for-character
with zero `open` tokens, enabling drop-in replacement upon community proof harvest.
-/

namespace NumberFieldKubilius2DMRT.Community

noncomputable section

/-- Exact statement of `L-goldbach-ms04-boolean-finite-difference-and-factorial-tv-bound` (`Boolean Default-Patch Finite-Difference Inversion and r-th Factorial-Moment Truncation Bound`).
Live URL: `https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-ms04-boolean-finite-difference-and-factorial-tv-bound`
Upstream community module: `Conjectures.Goldbach.Ms04BooleanFiniteDifferenceAndFactorialTvBound`. -/
def Task01Stmt : Prop :=
  letI := Classical.propDecidable;
  ∀ (n r : ℕ) (d0 x : Fin n → ℕ × ℕ) (F : (Fin n → ℕ × ℕ) → ℝ),
    1 ≤ r →
    (∀ y : Fin n → ℕ × ℕ, |F y| ≤ 1) →
    let patch : Finset (Fin n) → (Fin n → ℕ × ℕ) := fun T i =>
      if i ∈ T then x i else d0 i
    let Delta_F : Finset (Fin n) → ℝ := fun S =>
      (S.powerset).sum (fun T => (-1 : ℝ) ^ (S.card - T.card) * F (patch T))
    let dev : ℕ := ((Finset.univ : Finset (Fin n)).filter (fun i => x i ≠ d0 i)).card
    (∀ S : Finset (Fin n), (∃ i ∈ S, x i = d0 i) → Delta_F S = 0) ∧
    (∀ S : Finset (Fin n), |Delta_F S| ≤ (2 : ℝ) ^ S.card) ∧
    ((Finset.univ : Finset (Finset (Fin n))).sum Delta_F = F x) ∧
    (|F x - (((Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card < r)).sum Delta_F)| ≤
      ((3 : ℝ) ^ r) * (Nat.choose dev r : ℝ))

/-- Named alias for `Task01Stmt` (`L-goldbach-ms04-boolean-finite-difference-and-factorial-tv-bound`). -/
abbrev CommunityBooleanFiniteDifferenceAndFactorialTvBoundStmt : Prop := Task01Stmt

/-- Exact statement of `L-goldbach-ms04-adjacent-valuation-charfun-gaussian-envelope` (`Number-Field Local Adjacent-Valuation Characteristic Function Approximation and Quadratic Gaussian Decay`).
Live URL: `https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-ms04-adjacent-valuation-charfun-gaussian-envelope`
Upstream community module: `Conjectures.Goldbach.Ms04AdjacentValuationCharfunGaussianEnvelope`. -/
def Task02Stmt : Prop :=
  letI := Classical.propDecidable;
  let phi_om : ℕ → ℝ → ℝ → ℂ := fun P s t =>
    (((1 - 2 / (P : ℝ) : ℝ) : ℂ)) +
      (((1 / (P : ℝ) : ℝ) : ℂ)) *
        (Complex.exp ((s : ℂ) * Complex.I) + Complex.exp ((t : ℂ) * Complex.I))
  let phi_Om : ℕ → ℝ → ℝ → ℂ := fun P s t =>
    (((1 - 2 / (P : ℝ) : ℝ) : ℂ)) +
      ((((1 - 1 / (P : ℝ)) : ℝ) : ℂ)) *
        (Complex.exp ((s : ℂ) * Complex.I) / ((P : ℂ) - Complex.exp ((s : ℂ) * Complex.I)) +
         Complex.exp ((t : ℂ) * Complex.I) / ((P : ℂ) - Complex.exp ((t : ℂ) * Complex.I)))
  (∀ P : ℕ, 2 ≤ P → phi_om P 0 0 = 1 ∧ phi_Om P 0 0 = 1) ∧
  (∀ (P : ℕ) (s t : ℝ), 2 ≤ P →
    ‖phi_Om P s t - phi_om P s t‖ ≤ 4 / ((P : ℝ) * ((P : ℝ) - 1))) ∧
  (∃ c0 : ℝ, 0 < c0 ∧
    ∀ (P : ℕ) (s t : ℝ),
      5 ≤ P → |s| ≤ Real.pi → |t| ≤ Real.pi →
      ‖phi_om P s t‖ ≤ Real.exp (- c0 * (s ^ 2 + t ^ 2) / (P : ℝ)) ∧
      ‖phi_Om P s t‖ ≤ Real.exp (- c0 * (s ^ 2 + t ^ 2) / (P : ℝ)))

/-- Named alias for `Task02Stmt` (`L-goldbach-ms04-adjacent-valuation-charfun-gaussian-envelope`). -/
abbrev CommunityAdjacentValuationCharfunGaussianEnvelopeStmt : Prop := Task02Stmt

/-- Exact statement of `L-goldbach-ms04-multiscale-dyadic-budget-and-stopping-witness` (`Dyadic Sieve Level Series sum 2(l+2)2^{-l} = 12, Stopping-Scale Divisor Witness and Rankin Tilted Factor`).
Live URL: `https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-ms04-multiscale-dyadic-budget-and-stopping-witness`
Upstream community module: `Conjectures.Goldbach.Ms04MultiscaleDyadicBudgetAndStoppingWitness`. -/
def Task03Stmt : Prop :=
  letI := Classical.propDecidable;
  (Summable (fun l : ℕ => (((2 * (l + 2) : ℕ) : ℝ)) * ((2 : ℝ) ^ (- (l : ℤ)))) ∧
   (∑' l : ℕ, (((2 * (l + 2) : ℕ) : ℝ)) * ((2 : ℝ) ^ (- (l : ℤ)))) = 12) ∧
  (∀ (n : ℕ) (I : Finset (Fin n)) (N_f : Fin n → ℝ) (B : ℝ),
    1 < B →
    (∀ i ∈ I, 1 ≤ N_f i ∧ N_f i ≤ B) →
    B < I.prod N_f →
    ∃ D : Finset (Fin n), D ⊆ I ∧ B < D.prod N_f ∧ D.prod N_f ≤ B ^ 2) ∧
  (∀ (w : ℝ) (P : ℕ),
    Real.exp 2 ≤ w → 2 ≤ P → (P : ℝ) ≤ w →
    let s : ℝ := 1 / Real.log w
    0 < (P : ℝ) - (P : ℝ) ^ s ∧
    1 + 2 * ((P : ℝ) ^ s - 1) / ((P : ℝ) - (P : ℝ) ^ s) ≤
      Real.exp (24 * Real.log (P : ℝ) / ((P : ℝ) * Real.log w)))

/-- Named alias for `Task03Stmt` (`L-goldbach-ms04-multiscale-dyadic-budget-and-stopping-witness`). -/
abbrev CommunityMultiscaleDyadicBudgetAndStoppingWitnessStmt : Prop := Task03Stmt

/-- Exact statement of `L-goldbach-ms04-shifted-archimedean-bessel-shear-profile` (`Shifted Gaussian Archimedean Character Bessel Profile Phi(a) = 2 int_0^1 r J_0(a/r) dr Asymptotic`).
Live URL: `https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-ms04-shifted-archimedean-bessel-shear-profile`
Upstream community module: `Conjectures.Goldbach.Ms04ShiftedArchimedeanBesselShearProfile`. -/
def Task04Stmt : Prop :=
  letI := Classical.propDecidable;
  let J0 : ℝ → ℝ := fun u =>
    (1 / (2 * Real.pi)) *
      intervalIntegral (fun theta : ℝ => Real.cos (u * Real.sin theta))
        0 (2 * Real.pi) MeasureTheory.volume
  let Phi_bessel : ℝ → ℝ := fun a =>
    2 * intervalIntegral (fun r : ℝ => r * J0 (a / r)) 0 1 MeasureTheory.volume
  Phi_bessel 0 = 1 ∧
  ∃ C_B : ℝ, 0 < C_B ∧
    ∀ a : ℝ, 1 ≤ a →
      |Phi_bessel a -
        (- 2 * Real.sqrt (2 / Real.pi) * (a ^ (- (3 / 2 : ℝ))) * Real.sin (a - Real.pi / 4))| ≤
        C_B * (a ^ (- (5 / 2 : ℝ)))

/-- Named alias for `Task04Stmt` (`L-goldbach-ms04-shifted-archimedean-bessel-shear-profile`). -/
abbrev CommunityShiftedArchimedeanBesselShearProfileStmt : Prop := Task04Stmt

/-- Exact statement of `L-goldbach-ms04-gaussian-unit-compatibility-and-modp-conic` (`Gaussian Unit Associate Compatibility Projector and Mod-p Shifted Quadratic Conic Count v^2 = u(u+1)`).
Live URL: `https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-ms04-gaussian-unit-compatibility-and-modp-conic`
Upstream community module: `Conjectures.Goldbach.Ms04GaussianUnitCompatibilityAndModpConic`. -/
def Task05Stmt : Prop :=
  letI := Classical.propDecidable;
  (∀ (zeta : ℂ) (k : ℤ),
    zeta ^ (4 : ℕ) = 1 →
    let w : ℂ := zeta * (Complex.I ^ k)
    w ^ (4 : ℕ) = 1 ∧
    (Finset.range 4).sum (fun j => w ^ j) = (if w = 1 then 4 else 0)) ∧
  (∀ (p : ℕ) [NeZero p],
    p.Prime → 3 ≤ p →
    (((Finset.univ : Finset (ZMod p × ZMod p)).filter
      (fun uv => uv.2 ^ 2 = uv.1 * (uv.1 + 1))).card = p - 1) ∧
    (p % 8 = 1 → ∃ zeta : ZMod p, zeta ^ 2 = -1 ∧ IsSquare zeta))

/-- Named alias for `Task05Stmt` (`L-goldbach-ms04-gaussian-unit-compatibility-and-modp-conic`). -/
abbrev CommunityGaussianUnitCompatibilityAndModpConicStmt : Prop := Task05Stmt

/-- Exact statement of `L-goldbach-ms04-shifted-gaussian-prime-squarefree-euler-law` (`First-Quadrant Gaussian Associate Uniqueness and Shifted Gaussian Prime Squarefree Asymptotic`).
Live URL: `https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-ms04-shifted-gaussian-prime-squarefree-euler-law`
Upstream community module: `Conjectures.Goldbach.Ms04ShiftedGaussianPrimeSquarefreeEulerLaw`. -/
def Task06Stmt : Prop :=
  letI := Classical.propDecidable;
  let N_g : ℤ × ℤ → ℤ := fun z => z.1 ^ 2 + z.2 ^ 2
  let mul_g : (ℤ × ℤ) → (ℤ × ℤ) → (ℤ × ℤ) := fun z w =>
    (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)
  let isPrime_g : (ℤ × ℤ) → Prop := fun pi_g =>
    1 < N_g pi_g ∧ ∀ a b : ℤ × ℤ, mul_g a b = pi_g → N_g a = 1 ∨ N_g b = 1
  let isSqFree_g : (ℤ × ℤ) → Prop := fun w =>
    w ≠ (0, 0) ∧ ∀ pi_g : ℤ × ℤ, isPrime_g pi_g →
      ¬ (∃ q : ℤ × ℤ, mul_g (mul_g pi_g pi_g) q = w)
  (∀ z : ℤ × ℤ, z ≠ (0, 0) →
    ∃! z0 : ℤ × ℤ, 0 < z0.1 ∧ 0 ≤ z0.2 ∧ ∃ u : ℤ × ℤ, N_g u = 1 ∧ mul_g u z0 = z) ∧
  (∀ B0 : ℝ, 0 < B0 →
    ∃ C_B0 : ℝ, 0 < C_B0 ∧
      Filter.Eventually (fun X : ℝ =>
        let R_b : ℤ := ⌊Real.sqrt X⌋₊ + 1
        let box : Finset (ℤ × ℤ) :=
          (Finset.Icc (-R_b) R_b) ×ˢ (Finset.Icc (-R_b) R_b)
        ∀ eta : ℤ × ℤ, eta ≠ (0, 0) → (N_g eta : ℝ) ≤ X →
          let prod_factor : ℤ × ℤ → ℝ := fun p_id =>
            if 0 < p_id.1 ∧ 0 ≤ p_id.2 ∧ isPrime_g p_id ∧ ¬ (∃ q : ℤ × ℤ, mul_g p_id q = eta) then
              1 - 1 / ((N_g p_id : ℝ) * ((N_g p_id : ℝ) - 1))
            else 1
          |(1 / (4 * X)) *
              ((box.filter (fun w =>
                isPrime_g w ∧ (N_g w : ℝ) ≤ X ∧ (w.1 + eta.1, w.2 + eta.2) ≠ (0, 0) ∧
                  isSqFree_g (w.1 + eta.1, w.2 + eta.2))).sum
                (fun w => Real.log (N_g w : ℝ))) -
            (∏' p_id : ℤ × ℤ, prod_factor p_id)| ≤
            C_B0 * (Real.log X) ^ (- B0))
        Filter.atTop)

/-- Named alias for `Task06Stmt` (`L-goldbach-ms04-shifted-gaussian-prime-squarefree-euler-law`). -/
abbrev CommunityShiftedGaussianPrimeSquarefreeEulerLawStmt : Prop := Task06Stmt

/-- Exact statement of `L-goldbach-ms04-polar-cylinder-archimedean-hybrid-large-sieve` (`2D Gaussian Polar-Cylinder Hybrid Mean-Square Large Sieve (M + sqrt Z)(T + sqrt Z)`).
Live URL: `https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-ms04-polar-cylinder-archimedean-hybrid-large-sieve`
Upstream community module: `Conjectures.Goldbach.Ms04PolarCylinderArchimedeanHybridLargeSieve`. -/
def Task07Stmt : Prop :=
  letI := Classical.propDecidable;
  ∃ C_ms : ℝ, 0 < C_ms ∧
    ∀ (Z M : ℕ) (T : ℝ) (a : ℤ × ℤ → ℂ),
      1 ≤ Z → 0 ≤ T →
      let B_rad : ℤ := 2 * (Z : ℤ)
      let S_ann : Finset (ℤ × ℤ) :=
        ((Finset.Icc (-B_rad) B_rad) ×ˢ (Finset.Icc (-B_rad) B_rad)).filter
          (fun z => (Z : ℤ) ≤ z.1 ^ 2 + z.2 ^ 2 ∧ z.1 ^ 2 + z.2 ^ 2 ≤ 2 * (Z : ℤ))
      ((Finset.Icc (-(M : ℤ)) (M : ℤ)).sum (fun m : ℤ =>
        intervalIntegral (fun t : ℝ =>
          ‖S_ann.sum (fun z =>
            let zc : ℂ := (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
            a z * ((zc / (‖zc‖ : ℂ)) ^ m) *
              Complex.exp (((t * Real.log ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I))‖ ^ 2)
          (-T) T MeasureTheory.volume)) ≤
        C_ms * ((M : ℝ) + Real.sqrt (Z : ℝ)) * (T + Real.sqrt (Z : ℝ)) *
          (S_ann.sum (fun z => ‖a z‖ ^ 2))

/-- Named alias for `Task07Stmt` (`L-goldbach-ms04-polar-cylinder-archimedean-hybrid-large-sieve`). -/
abbrev CommunityPolarCylinderArchimedeanHybridLargeSieveStmt : Prop := Task07Stmt

/-- Exact statement of `L-goldbach-ms04-band-hit-2k-moment-and-minor-arc-phase-bound` (`Prime-Band Hit-Count 2k-th Moment (2k M_0)^{2k} Bound and Minor-Arc Exponential Difference Inequality`).
Live URL: `https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-ms04-band-hit-2k-moment-and-minor-arc-phase-bound`
Upstream community module: `Conjectures.Goldbach.Ms04BandHit2kMomentAndMinorArcPhaseBound`. -/
def Task08Stmt : Prop :=
  letI := Classical.propDecidable;
  (∀ (N_pts M_ev k : ℕ) (P_norm : Fin M_ev → ℝ) (dvd_rel : Fin M_ev → Fin N_pts → Prop)
     (C0 V M0 : ℝ),
    1 ≤ k → 1 ≤ C0 → 1 ≤ V → 1 ≤ M0 →
    (∀ p : Fin M_ev, 2 ≤ P_norm p) →
    (∀ S : Finset (Fin M_ev), S.Nonempty →
      (((Finset.univ : Finset (Fin N_pts)).filter (fun z => ∀ p ∈ S, dvd_rel p z)).card : ℝ) ≤
        C0 * V / (S.prod P_norm)) →
    ((Finset.univ : Finset (Fin M_ev)).sum (fun p => 1 / P_norm p)) ≤ M0 →
    ((Finset.univ : Finset (Fin N_pts)).sum (fun z =>
      ((((Finset.univ : Finset (Fin M_ev)).filter (fun p => dvd_rel p z)).card : ℝ) ^ (2 * k)))) ≤
      C0 * V * ((((2 * k : ℕ) : ℝ) * M0) ^ (2 * k))) ∧
  (∀ (t : ℝ) (N : ℕ),
    let distZ : ℝ := |t - ((⌊t + (1 / 2 : ℝ)⌋ : ℤ) : ℝ)|
    4 * distZ ≤ ‖(1 : ℂ) - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))‖ ∧
    2 * distZ *
      ‖(Finset.Icc (1 : ℕ) N).sum
        (fun n : ℕ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((t * (n : ℝ) : ℝ) : ℂ))))‖ ≤ 1)

/-- Named alias for `Task08Stmt` (`L-goldbach-ms04-band-hit-2k-moment-and-minor-arc-phase-bound`). -/
abbrev CommunityBandHit2kMomentAndMinorArcPhaseBoundStmt : Prop := Task08Stmt

end
end NumberFieldKubilius2DMRT.Community
