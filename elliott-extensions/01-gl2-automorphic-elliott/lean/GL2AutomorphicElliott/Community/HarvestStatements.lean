import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
Exact pure-Mathlib statements matching the 8 live parallel community tasks for Manuscript 01
published on `https://www.goldbach.tech` (`desk: goldbach`, `route_id: pascadi-spectral-sieve`):

1. `L-goldbach-ms01-piltz-power-submult-and-divisor-moment` (`points_base = 240`, harvest module `Conjectures.Goldbach.Ms01PiltzPowerSubmultAndDivisorMoment`)
2. `L-goldbach-ms01-satake-divisor-envelope-and-sato-tate-cm-means` (`points_base = 280`, harvest module `Conjectures.Goldbach.Ms01SatakeDivisorEnvelopeAndSatoTateCmMeans`)
3. `L-goldbach-ms01-ramare-marked-replacement-and-shifted-bijection` (`points_base = 220`, harvest module `Conjectures.Goldbach.Ms01RamareMarkedReplacementAndShiftedBijection`)
4. `L-goldbach-ms01-noncoprime-ap-gcd-factor-and-holder-restoration` (`points_base = 280`, harvest module `Conjectures.Goldbach.Ms01NoncoprimeApGcdFactorAndHolderRestoration`)
5. `L-goldbach-ms01-inclusion-exclusion-divisor-envelope-and-tail` (`points_base = 260`, harvest module `Conjectures.Goldbach.Ms01InclusionExclusionDivisorEnvelopeAndTail`)
6. `L-goldbach-ms01-poisson-fourier-identity-and-gaussian-local-bound` (`points_base = 380`, harvest module `Conjectures.Goldbach.Ms01PoissonFourierIdentityAndGaussianLocalBound`)
7. `L-goldbach-ms01-vaaler-selberg-chebyshev-sato-tate-sandwich` (`points_base = 360`, harvest module `Conjectures.Goldbach.Ms01VaalerSelbergChebyshevSatoTateSandwich`)
8. `L-goldbach-ms01-truncated-omega-dirichlet-diff-and-totient-euler` (`points_base = 360`, harvest module `Conjectures.Goldbach.Ms01TruncatedOmegaDirichletDiffAndTotientEuler`)

Every `Task0XStmt` definition below matches the published JSON `statement` string character-for-character
with zero `open` tokens, enabling drop-in replacement upon community proof harvest.
-/

namespace GL2AutomorphicElliott.Community

noncomputable section

/-- Exact statement of `L-goldbach-ms01-piltz-power-submult-and-divisor-moment` (`Piltz Divisor Power Injection d_C(n)^j <= d_{C^j}(n) and Explicit Prefix Moment Bound`).
Live URL: `https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-ms01-piltz-power-submult-and-divisor-moment`
Upstream community module: `Conjectures.Goldbach.Ms01PiltzPowerSubmultAndDivisorMoment`. -/
def Task01Stmt : Prop :=
  letI := Classical.propDecidable;
  let d_piltz : ℕ → ℕ → ℕ := fun k n =>
    ((Finset.univ : Finset (Fin k → Finset.Icc 1 n)).filter
      (fun f => Finset.prod Finset.univ (fun i : Fin k => ((f i : Finset.Icc 1 n) : ℕ)) = n)).card
  (∀ (A B n : ℕ), 1 ≤ A → 1 ≤ B → 1 ≤ n →
    d_piltz A n * d_piltz B n ≤ d_piltz (A * B) n) ∧
  (∀ (C j n : ℕ), 1 ≤ C → 1 ≤ j → 1 ≤ n →
    (d_piltz C n) ^ j ≤ d_piltz (C ^ j) n) ∧
  (∀ (k N : ℕ), 1 ≤ k → 1 ≤ N →
    ((Finset.Icc 1 N).sum (fun n => (d_piltz k n : ℝ))) ≤
      (N : ℝ) * (1 + Real.log (N : ℝ)) ^ (k - 1))

/-- Named alias for `Task01Stmt` (`L-goldbach-ms01-piltz-power-submult-and-divisor-moment`). -/
abbrev CommunityPiltzPowerSubmultAndDivisorMomentStmt : Prop := Task01Stmt

/-- Exact statement of `L-goldbach-ms01-satake-divisor-envelope-and-sato-tate-cm-means` (`GL(2) Satake Homogeneous Envelope |lambda(n)| <= d_2(n) n^theta and Sato–Tate vs CM Prime Mean Integrals`).
Live URL: `https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-ms01-satake-divisor-envelope-and-sato-tate-cm-means`
Upstream community module: `Conjectures.Goldbach.Ms01SatakeDivisorEnvelopeAndSatoTateCmMeans`. -/
def Task02Stmt : Prop :=
  letI := Classical.propDecidable;
  (∀ (lam alpha beta : ℕ → ℂ) (theta : ℝ),
    0 ≤ theta →
    lam 1 = 1 →
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Nat.Coprime m n → lam (m * n) = lam m * lam n) →
    (∀ p : ℕ, p.Prime → ‖alpha p‖ ≤ (p : ℝ) ^ theta ∧ ‖beta p‖ ≤ (p : ℝ) ^ theta) →
    (∀ p r : ℕ, p.Prime → 1 ≤ r →
      lam (p ^ r) = (Finset.Icc 0 r).sum (fun j => (alpha p) ^ j * (beta p) ^ (r - j))) →
    ∀ n : ℕ, 1 ≤ n → ‖lam n‖ ≤ ((Nat.divisors n).card : ℝ) * (n : ℝ) ^ theta) ∧
  (intervalIntegral (fun u : ℝ => |2 * Real.cos u| * ((2 / Real.pi) * (Real.sin u) ^ 2))
      0 Real.pi MeasureTheory.volume = 8 / (3 * Real.pi)) ∧
  ((1 / 2 : ℝ) * ((1 / (2 * Real.pi)) *
      intervalIntegral (fun u : ℝ => ‖(1 : ℂ) + Complex.exp ((u : ℂ) * Complex.I)‖)
        (-Real.pi) Real.pi MeasureTheory.volume) = 2 / Real.pi)

/-- Named alias for `Task02Stmt` (`L-goldbach-ms01-satake-divisor-envelope-and-sato-tate-cm-means`). -/
abbrev CommunitySatakeDivisorEnvelopeAndSatoTateCmMeansStmt : Prop := Task02Stmt

/-- Exact statement of `L-goldbach-ms01-ramare-marked-replacement-and-shifted-bijection` (`Non-Complete-Multiplicative Ramaré Marked Weight Replacement and Off-Diagonal Shifted Convolution Bijection`).
Live URL: `https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-ms01-ramare-marked-replacement-and-shifted-bijection`
Upstream community module: `Conjectures.Goldbach.Ms01RamareMarkedReplacementAndShiftedBijection`. -/
def Task03Stmt : Prop :=
  letI := Classical.propDecidable;
  (∀ (Q : Finset ℕ) (g : ℕ → ℂ) (B : ℕ → ℝ) (C : ℝ),
    (∀ p ∈ Q, p.Prime) →
    1 ≤ C →
    (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → g (a * b) = g a * g b) →
    (∀ t : ℕ, 1 ≤ t → 0 ≤ B t ∧ ‖g t‖ ≤ B t) →
    (∀ d t : ℕ, 1 ≤ t → d ∣ t → B (t / d) ≤ B t) →
    (∀ p ∈ Q, ‖g p‖ ≤ C) →
    let r : ℕ → ℕ := fun t => (Q.filter (fun p => p ∣ t)).card
    let g_mark : ℕ → ℂ := fun t =>
      (Q.filter (fun p => p ∣ t)).sum
        (fun p => (g p * g (t / p)) / (((1 + r (t / p) : ℕ) : ℂ)))
    (∀ t : ℕ, 1 ≤ t → 1 ≤ r t → (∀ p ∈ Q, ¬ (p ^ 2 ∣ t)) → g_mark t = g t) ∧
    (∀ t : ℕ, 1 ≤ t → ‖g_mark t‖ ≤ C * B t)) ∧
  (∀ (p p' : ℕ) (h u v : ℤ),
    p.Prime → p'.Prime → p ≠ p' →
    ((p' : ℤ) * u - (p : ℤ) * v = ((p : ℤ) - (p' : ℤ)) * h ↔
      ∃ m : ℤ, u + h = (p : ℤ) * m ∧ v + h = (p' : ℤ) * m))

/-- Named alias for `Task03Stmt` (`L-goldbach-ms01-ramare-marked-replacement-and-shifted-bijection`). -/
abbrev CommunityRamareMarkedReplacementAndShiftedBijectionStmt : Prop := Task03Stmt

/-- Exact statement of `L-goldbach-ms01-noncoprime-ap-gcd-factor-and-holder-restoration` (`Non-Coprime Modulus Progression Reduction, Local Prime-Power GCD Bound and Hölder Divisor Weight Restoration`).
Live URL: `https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-ms01-noncoprime-ap-gcd-factor-and-holder-restoration`
Upstream community module: `Conjectures.Goldbach.Ms01NoncoprimeApGcdFactorAndHolderRestoration`. -/
def Task04Stmt : Prop :=
  letI := Classical.propDecidable;
  (∀ (r u l : ℕ) (b : ℤ),
    1 ≤ r → 1 ≤ u → 1 ≤ l → Nat.Coprime u l →
    let d : ℕ := Nat.gcd r l
    ((∃ v : ℤ, Int.ModEq (l : ℤ) (((r * u : ℕ) : ℤ) * v) b) → (d : ℤ) ∣ b) ∧
    ((d : ℤ) ∣ b → ∃! v0 : ℕ, v0 < l / d ∧
      ∀ v : ℤ, Int.ModEq (l : ℤ) (((r * u : ℕ) : ℤ) * v) b ↔
        Int.ModEq (((l / d : ℕ) : ℤ)) v (v0 : ℤ))) ∧
  (∀ (p e J : ℕ), p.Prime →
    ((Finset.Icc 0 J).sum (fun j =>
      ((j + 1 : ℕ) : ℝ) * ((Nat.gcd (p ^ j) (p ^ e) : ℕ) : ℝ) / ((p ^ j : ℕ) : ℝ))) ≤
      4 * (((e + 1 : ℕ) : ℝ) ^ 2)) ∧
  (∀ (S : Finset ℕ) (nu w : ℕ → ℝ) (g : ℕ → ℂ) (K : ℕ),
    2 ≤ K →
    (∀ n ∈ S, 0 ≤ nu n ∧ 0 ≤ w n ∧ ‖g n‖ ≤ w n) →
    ‖S.sum (fun n => ((nu n : ℝ) : ℂ) * g n)‖ ^ K ≤
      (S.sum nu) ^ (K - 1) * (S.sum (fun n => nu n * (w n) ^ K)))

/-- Named alias for `Task04Stmt` (`L-goldbach-ms01-noncoprime-ap-gcd-factor-and-holder-restoration`). -/
abbrev CommunityNoncoprimeApGcdFactorAndHolderRestorationStmt : Prop := Task04Stmt

/-- Exact statement of `L-goldbach-ms01-inclusion-exclusion-divisor-envelope-and-tail` (`Truncated Sieve Model Inclusion–Exclusion Divisor Envelope and Factorial Harmonic Tail Bound`).
Live URL: `https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-ms01-inclusion-exclusion-divisor-envelope-and-tail`
Upstream community module: `Conjectures.Goldbach.Ms01InclusionExclusionDivisorEnvelopeAndTail`. -/
def Task05Stmt : Prop :=
  letI := Classical.propDecidable;
  ∀ (PW : Finset ℕ) (j0 : ℕ),
    (∀ p ∈ PW, p.Prime) → 1 ≤ j0 →
    let S : ℕ → Finset ℕ := fun n => PW.filter (fun p => p ∣ n)
    let M_ie : ℕ → ℝ := fun n =>
      (((S n).powerset.filter (fun I => I.card < j0)).sum (fun I => (-1 : ℝ) ^ I.card))
    (∀ n : ℕ, 1 ≤ n →
      |M_ie n - (if (S n).card = 0 then (1 : ℝ) else 0)| ≤
        (Nat.choose (S n).card j0 : ℝ) ∧
      (Nat.choose (S n).card j0 : ℝ) ≤ ((Nat.divisors n).card : ℝ)) ∧
    (∀ X : ℕ, 1 ≤ X →
      ((Finset.Icc 1 X).sum (fun n => (Nat.choose (S n).card j0 : ℝ))) *
        (Nat.factorial j0 : ℝ) ≤
          (X : ℝ) * (PW.sum (fun p => 1 / (p : ℝ))) ^ j0)

/-- Named alias for `Task05Stmt` (`L-goldbach-ms01-inclusion-exclusion-divisor-envelope-and-tail`). -/
abbrev CommunityInclusionExclusionDivisorEnvelopeAndTailStmt : Prop := Task05Stmt

/-- Exact statement of `L-goldbach-ms01-poisson-fourier-identity-and-gaussian-local-bound` (`Exact Poisson Characteristic Fourier Identity and Uniform O(1/v) Local Gaussian Approximation`).
Live URL: `https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-ms01-poisson-fourier-identity-and-gaussian-local-bound`
Upstream community module: `Conjectures.Goldbach.Ms01PoissonFourierIdentityAndGaussianLocalBound`. -/
def Task06Stmt : Prop :=
  letI := Classical.propDecidable;
  let E_v : ℝ → ℝ → ℂ := fun v t =>
    Complex.exp ((v : ℂ) * (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) - 1))
  let D_v : ℝ → ℤ → ℝ := fun v k =>
    (1 / Real.sqrt (2 * Real.pi * v)) * Real.exp (- (((k : ℝ) - v) ^ 2) / (2 * v))
  (∀ (v : ℝ) (k : ℤ),
    intervalIntegral
      (fun t : ℝ => E_v v t * Complex.exp (- 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (t : ℂ)))
      (- (1 / 2 : ℝ)) (1 / 2 : ℝ) MeasureTheory.volume =
      if 0 ≤ k then
        (((Real.exp (-v) * v ^ k.toNat / (Nat.factorial k.toNat : ℝ)) : ℝ) : ℂ)
      else 0) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ (v : ℝ) (k : ℤ), 1 ≤ v →
    |(if 0 ≤ k then Real.exp (-v) * v ^ k.toNat / (Nat.factorial k.toNat : ℝ) else 0) -
      D_v v k| ≤ C / v)

/-- Named alias for `Task06Stmt` (`L-goldbach-ms01-poisson-fourier-identity-and-gaussian-local-bound`). -/
abbrev CommunityPoissonFourierIdentityAndGaussianLocalBoundStmt : Prop := Task06Stmt

/-- Exact statement of `L-goldbach-ms01-vaaler-selberg-chebyshev-sato-tate-sandwich` (`SU(2) Chebyshev Orthogonality and Vaaler–Selberg Interval Polynomial Sandwich on [0, pi]`).
Live URL: `https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-ms01-vaaler-selberg-chebyshev-sato-tate-sandwich`
Upstream community module: `Conjectures.Goldbach.Ms01VaalerSelbergChebyshevSatoTateSandwich`. -/
def Task07Stmt : Prop :=
  letI := Classical.propDecidable;
  let U_cheb : ℕ → ℝ → ℝ := fun m t =>
    ((Finset.Icc 0 m).sum (fun j =>
      Complex.exp ((((2 * (j : ℤ) - (m : ℤ) : ℤ) : ℝ) * t : ℝ) * Complex.I))).re
  let mu_ST : ℝ → ℝ → ℝ := fun a b =>
    (2 / Real.pi) * intervalIntegral (fun t : ℝ => (Real.sin t) ^ 2) a b MeasureTheory.volume
  (∀ (m : ℕ) (t : ℝ), Real.sin t * U_cheb m t = Real.sin (((m + 1 : ℕ) : ℝ) * t)) ∧
  (∀ m : ℕ,
    (2 / Real.pi) *
      intervalIntegral (fun t : ℝ => U_cheb m t * (Real.sin t) ^ 2) 0 Real.pi MeasureTheory.volume =
      if m = 0 then 1 else 0) ∧
  (∃ C_V : ℝ, 0 < C_V ∧
    ∀ (a b : ℝ) (M : ℕ), 0 ≤ a → a ≤ b → b ≤ Real.pi → 2 ≤ M →
      ∃ (b_minus b_plus : ℕ → ℝ),
        (∀ m ≤ M, |b_minus m| ≤ C_V ∧ |b_plus m| ≤ C_V) ∧
        |b_minus 0 - mu_ST a b| ≤ C_V / (M : ℝ) ∧
        |b_plus 0 - mu_ST a b| ≤ C_V / (M : ℝ) ∧
        ∀ t : ℝ, 0 ≤ t → t ≤ Real.pi →
          (Finset.Icc 0 M).sum (fun m => b_minus m * U_cheb m t) ≤
            (if a ≤ t ∧ t ≤ b then (1 : ℝ) else 0) ∧
          (if a ≤ t ∧ t ≤ b then (1 : ℝ) else 0) ≤
            (Finset.Icc 0 M).sum (fun m => b_plus m * U_cheb m t))

/-- Named alias for `Task07Stmt` (`L-goldbach-ms01-vaaler-selberg-chebyshev-sato-tate-sandwich`). -/
abbrev CommunityVaalerSelbergChebyshevSatoTateSandwichStmt : Prop := Task07Stmt

/-- Exact statement of `L-goldbach-ms01-truncated-omega-dirichlet-diff-and-totient-euler` (`Truncated Prime-Multiplicity Convolution z^{u_0} = 1 * b_z, d_2 Majorant and Shifted Totient Euler Product`).
Live URL: `https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-ms01-truncated-omega-dirichlet-diff-and-totient-euler`
Upstream community module: `Conjectures.Goldbach.Ms01TruncatedOmegaDirichletDiffAndTotientEuler`. -/
def Task08Stmt : Prop :=
  letI := Classical.propDecidable;
  ∀ (Z0 h : ℕ) (z : ℂ),
    1 ≤ h → ‖z‖ ≤ 1 →
    let u0 : ℕ → ℕ := fun n => (n.primeFactorsList.filter (fun q => q ≤ Z0)).length
    let bz : ℕ → ℂ := fun d =>
      if 1 ≤ d ∧ (∀ q ∈ d.primeFactors, q ≤ Z0) then
        (z - 1) ^ d.primeFactors.card * z ^ (d.primeFactorsList.length - d.primeFactors.card)
      else 0
    (∀ n : ℕ, 1 ≤ n → (Nat.divisors n).sum bz = z ^ (u0 n)) ∧
    (∀ d : ℕ, 1 ≤ d → ‖bz d‖ ≤ ((Nat.divisors d).card : ℝ)) ∧
    Summable (fun d : ℕ => if 1 ≤ d ∧ Nat.Coprime d h then ‖bz d‖ / (Nat.totient d : ℝ) else 0) ∧
    (∑' d : ℕ, (if 1 ≤ d ∧ Nat.Coprime d h then bz d / (Nat.totient d : ℂ) else 0)) =
      ((Nat.primesLE Z0).filter (fun q => ¬ (q ∣ h))).prod
        (fun q => 1 + (z - 1) / ((((q - 1 : ℕ) : ℂ)) * (1 - z / (q : ℂ))))

/-- Named alias for `Task08Stmt` (`L-goldbach-ms01-truncated-omega-dirichlet-diff-and-totient-euler`). -/
abbrev CommunityTruncatedOmegaDirichletDiffAndTotientEulerStmt : Prop := Task08Stmt

end
end GL2AutomorphicElliott.Community
