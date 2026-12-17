import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
Exact pure-Mathlib statements matching the 8 live parallel community tasks for Manuscript 03
published on `https://www.goldbach.tech` (`desk: goldbach`, `route_id: pascadi-spectral-sieve`):

1. `L-goldbach-ms03-ordered-band-first-k-hit-and-nonunit-ap-split` (`points_base = 300`, harvest module `Conjectures.Goldbach.Ms03OrderedBandFirstKHitAndNonunitApSplit`)
2. `L-goldbach-ms03-rough-vaughan-identity-and-shift-divisor-tail` (`points_base = 340`, harvest module `Conjectures.Goldbach.Ms03RoughVaughanIdentityAndShiftDivisorTail`)
3. `L-goldbach-ms03-sl2-moving-shift-root-transport-and-p1-fibers` (`points_base = 380`, harvest module `Conjectures.Goldbach.Ms03Sl2MovingShiftRootTransportAndP1Fibers`)
4. `L-goldbach-ms03-disk-phase-lift-and-slope-cell-spectral-holder` (`points_base = 360`, harvest module `Conjectures.Goldbach.Ms03DiskPhaseLiftAndSlopeCellSpectralHolder`)
5. `L-goldbach-ms03-unit-sobolev-and-sparse-dirichlet-supremum` (`points_base = 420`, harvest module `Conjectures.Goldbach.Ms03UnitSobolevAndSparseDirichletSupremum`)
6. `L-goldbach-ms03-weighted-bonferroni-and-two-class-ap-sieve` (`points_base = 320`, harvest module `Conjectures.Goldbach.Ms03WeightedBonferroniAndTwoClassApSieve`)
7. `L-goldbach-ms03-shifted-legendre-sum-and-polylog-coleman-vk` (`points_base = 480`, harvest module `Conjectures.Goldbach.Ms03ShiftedLegendreSumAndPolylogColemanVk`)
8. `L-goldbach-ms03-private-prime-flip-and-short-window-lower-bound` (`points_base = 360`, harvest module `Conjectures.Goldbach.Ms03PrivatePrimeFlipAndShortWindowLowerBound`)

Every `Task0XStmt` definition below matches the published JSON `statement` string character-for-character
with zero `open` tokens, enabling drop-in replacement upon community proof harvest.
-/

namespace PolylogShortIntervalElliott.Community

noncomputable section

/-- Exact statement of `L-goldbach-ms03-ordered-band-first-k-hit-and-nonunit-ap-split` (`Ordered Disjoint Prime-Band First-K-Hit Uniqueness, Active-Square Ramaré Extraction and Non-Unit AP Split`).
Live URL: `https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-ms03-ordered-band-first-k-hit-and-nonunit-ap-split`
Upstream community module: `Conjectures.Goldbach.Ms03OrderedBandFirstKHitAndNonunitApSplit`. -/
def Task01Stmt : Prop :=
  letI := Classical.propDecidable;
  (∀ (B0 K : ℕ) (bands : Fin B0 → Finset ℕ),
    1 ≤ K → K ≤ B0 →
    (∀ i j : Fin B0, i ≠ j → Disjoint (bands i) (bands j)) →
    (∀ i : Fin B0, ∀ p ∈ bands i, p.Prime) →
    let omega_b : Fin B0 → ℕ → ℕ := fun i m => ((bands i).filter (fun p => p ∣ m)).card
    let hitSet : ℕ → Finset (Fin B0) := fun N =>
      Finset.univ.filter (fun i : Fin B0 => 1 ≤ omega_b i N)
    let isFirstK : Finset (Fin B0) → ℕ → Prop := fun T N =>
      T.card = K ∧ T ⊆ hitSet N ∧
        ∀ j : Fin B0, j ∉ T → (∃ i ∈ T, j < i) → j ∉ hitSet N
    (∀ (N : ℕ) (T1 T2 : Finset (Fin B0)),
      isFirstK T1 N → isFirstK T2 N → T1 = T2) ∧
    (∀ N : ℕ, K ≤ (hitSet N).card ↔ ∃ T : Finset (Fin B0), isFirstK T N) ∧
    (∀ (T : Finset (Fin B0)) (f : ℕ → ℂ),
      T.card = K →
      (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → f (a * b) = f a * f b) →
      (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) →
      let A_T : Finset ℕ :=
        (Fintype.piFinset (fun i : Fin B0 => if i ∈ T then bands i else ({1} : Finset ℕ))).image
          (fun g => Finset.univ.prod g)
      let F_T : ℕ → ℂ := fun N =>
        (A_T.filter (fun a => a ∣ N)).sum (fun a =>
          let t : ℕ := N / a
          if ∀ j : Fin B0, j ∉ T → (∃ i ∈ T, j < i) → omega_b j t = 0 then
            f a * f t * (T.prod (fun i => (1 : ℂ) / (((1 + omega_b i t : ℕ) : ℂ))))
          else 0)
      (∀ N : ℕ, 1 ≤ N →
        (∀ i ∈ T, ∀ p ∈ bands i, ¬ (p ^ 2 ∣ N)) →
        F_T N = (if isFirstK T N then f N else 0)) ∧
      (∀ N : ℕ, 1 ≤ N → ‖F_T N‖ ≤ 1))) ∧
  (∀ (l a t : ℕ) [NeZero l] (b' : ZMod l),
    Nat.Coprime a l →
    (if (((a * t : ℕ) : ZMod l) = b') then (1 : ℂ) else 0) =
      ((Finset.univ : Finset (ZMod l)).filter (fun u => IsUnit u)).sum (fun u =>
        (if u * (t : ZMod l) = b' then (1 : ℂ) else 0) *
          ((1 / (Nat.totient l : ℂ)) *
            (Finset.univ : Finset (DirichletCharacter ℂ l)).sum
              (fun chi => chi (a : ZMod l) * star (chi u)))))

/-- Named alias for `Task01Stmt` (`L-goldbach-ms03-ordered-band-first-k-hit-and-nonunit-ap-split`). -/
abbrev CommunityOrderedBandFirstKHitAndNonunitApSplitStmt : Prop := Task01Stmt

/-- Exact statement of `L-goldbach-ms03-rough-vaughan-identity-and-shift-divisor-tail` (`Z-Rough Möbius Vaughan Identity and Shift-Supported Piltz d_4(y_0)/y_0 Rankin Tail Bound`).
Live URL: `https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-ms03-rough-vaughan-identity-and-shift-divisor-tail`
Upstream community module: `Conjectures.Goldbach.Ms03RoughVaughanIdentityAndShiftDivisorTail`. -/
def Task02Stmt : Prop :=
  letI := Classical.propDecidable;
  (∀ (Z U0 : ℕ),
    1 ≤ Z → 1 ≤ U0 →
    let R_Z : ℕ → ℤ := fun n =>
      if 1 ≤ n ∧ (∀ p ∈ n.primeFactors, Z < p) then 1 else 0
    let F : ℕ → ℤ := fun n => ArithmeticFunction.moebius n * R_Z n
    let M : ℕ → ℤ := fun n => if n ≤ U0 then F n else 0
    let mu0 : ℕ → ℤ := fun n => if n ≤ U0 then ArithmeticFunction.moebius n else 0
    let e0 : ℕ → ℤ := fun n =>
      (if n = 1 then (1 : ℤ) else 0) - (Nat.divisors n).sum mu0
    let dconv : (ℕ → ℤ) → (ℕ → ℤ) → (ℕ → ℤ) := fun A B n =>
      (Nat.divisors n).sum (fun d => A d * B (n / d))
    ∀ n : ℕ, 1 ≤ n →
      dconv F R_Z n = (if n = 1 then 1 else 0) ∧
      F n = 2 * M n - dconv (dconv M M) R_Z n +
        dconv (fun k => (ArithmeticFunction.moebius k - mu0 k) * R_Z k)
          (fun k => e0 k * R_Z k) n) ∧
  (let d4 : ℕ → ℕ := fun y =>
    ((Finset.univ : Finset (Fin 4 → Finset.Icc 1 y)).filter
      (fun f => Finset.prod Finset.univ (fun i : Fin 4 => ((f i : Finset.Icc 1 y) : ℕ)) = y)).card
   ∀ (nu N : ℕ) (Y0 : ℝ),
    1 ≤ nu → 1 ≤ N → 1 ≤ Y0 →
    (((Finset.Icc (1 : ℕ) N).filter
      (fun y0 : ℕ => (∀ p ∈ y0.primeFactors, p ∣ nu) ∧ Y0 < (y0 : ℝ))).sum
        (fun y0 : ℕ => (d4 y0 : ℝ) / (y0 : ℝ))) ≤
      Y0 ^ (- (1 / 2 : ℝ)) * ((256 : ℝ) ^ nu.primeFactors.card))

/-- Named alias for `Task02Stmt` (`L-goldbach-ms03-rough-vaughan-identity-and-shift-divisor-tail`). -/
abbrev CommunityRoughVaughanIdentityAndShiftDivisorTailStmt : Prop := Task02Stmt

/-- Exact statement of `L-goldbach-ms03-sl2-moving-shift-root-transport-and-p1-fibers` (`Coprime Shift Equivalence, SL_2(Z) Moving-Shift Root Transport Bijection and SL_2(F_p) Fiber Count`).
Live URL: `https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-ms03-sl2-moving-shift-root-transport-and-p1-fibers`
Upstream community module: `Conjectures.Goldbach.Ms03Sl2MovingShiftRootTransportAndP1Fibers`. -/
def Task03Stmt : Prop :=
  letI := Classical.propDecidable;
  (∀ (a b : ℕ) (m k r s nu : ℤ),
    1 ≤ a → 1 ≤ b → Nat.Coprime a b →
    ((b : ℤ) * m * k - (a : ℤ) * r * s = nu * ((a : ℤ) - (b : ℤ)) ↔
      ∃ t : ℤ, m * k + nu = (a : ℤ) * t ∧ r * s + nu = (b : ℤ) * t)) ∧
  (∀ (u v c' d' nu : ℤ),
    u * d' - c' * v = 1 → nu ≠ 0 →
    let T_map : ℤ × ℤ → ℤ × ℤ := fun z =>
      (u * z.1 - nu * c' * z.2, v * z.1 - nu * d' * z.2)
    (∀ z w : ℤ × ℤ,
      (T_map z).1 * (T_map w).2 - (T_map z).2 * (T_map w).1 =
        - nu * (z.1 * w.2 - z.2 * w.1)) ∧
    (∀ Q : ℤ × ℤ,
      (Int.gcd Q.1 Q.2 = 1 ∧ nu ∣ (u * Q.2 - v * Q.1)) ↔
        ∃! z : ℤ × ℤ, T_map z = Q ∧ Int.gcd z.1 z.2 = 1 ∧ Int.gcd z.1 nu = 1)) ∧
  (∀ (p : ℕ) [NeZero p],
    p.Prime →
    let SL2_p : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p)) :=
      Finset.univ.filter (fun M => M.1.1 * M.2.2 - M.1.2 * M.2.1 = 1)
    SL2_p.card = (p - 1) * p * (p + 1) ∧
    ∀ z : ZMod p × ZMod p, z ≠ (0, 0) →
      (SL2_p.filter (fun M => M.1.1 * z.1 + M.1.2 * z.2 = 0)).card = p * (p - 1))

/-- Named alias for `Task03Stmt` (`L-goldbach-ms03-sl2-moving-shift-root-transport-and-p1-fibers`). -/
abbrev CommunitySl2MovingShiftRootTransportAndP1FibersStmt : Prop := Task03Stmt

/-- Exact statement of `L-goldbach-ms03-disk-phase-lift-and-slope-cell-spectral-holder` (`Unit-Disk Random Phase Expectation Lift on Coprime Supports and Slope-Cell Spectral (2, 2R/(R-1), 2R) Hölder Bound`).
Live URL: `https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-ms03-disk-phase-lift-and-slope-cell-spectral-holder`
Upstream community module: `Conjectures.Goldbach.Ms03DiskPhaseLiftAndSlopeCellSpectralHolder`. -/
def Task04Stmt : Prop :=
  letI := Classical.propDecidable;
  (∀ (P : Finset ℕ) (xi : ℕ → ℂ) (a b : ℕ),
    (∀ p ∈ P, p.Prime) →
    (∀ p ∈ P, ‖xi p‖ ≤ 1) →
    Squarefree a → Squarefree b →
    a.primeFactors ⊆ P → b.primeFactors ⊆ P → Nat.Coprime a b →
    let u_dir : ℂ → ℂ := fun w => if w = 0 then 1 else w / (‖w‖ : ℂ)
    let p_pos : ℂ → ℝ := fun w => (1 + ‖w‖) / 2
    let p_neg : ℂ → ℝ := fun w => (1 - ‖w‖) / 2
    let sigma : (↥P → Bool) → ℕ → ℂ := fun om n =>
      n.primeFactors.prod (fun p =>
        if h : p ∈ P then
          if om ⟨p, h⟩ then u_dir (xi p) else - u_dir (xi p)
        else 1)
    (∀ om : ↥P → Bool, ‖sigma om a‖ = 1 ∧ ‖sigma om b‖ = 1) ∧
    (Finset.univ : Finset (↥P → Bool)).sum (fun om =>
      (((Finset.univ : Finset ↥P).prod
        (fun p => if om p then p_pos (xi p.val) else p_neg (xi p.val)) : ℝ) : ℂ) *
        sigma om a * star (sigma om b)) =
      (a.primeFactors.prod xi) * star (b.primeFactors.prod xi)) ∧
  (∀ (N J R : ℕ) (A : Matrix (Fin N) (Fin N) ℂ)
     (f h : Fin J → Fin N → ℂ) (S_cell : Fin J → Finset (Fin N)),
    1 ≤ N → 1 ≤ R →
    (∀ (j : Fin J) (i : Fin N), i ∉ S_cell j → f j i = 0) →
    let B : Matrix (Fin N) (Fin N) ℂ := A * A.conjTranspose
    let t_tr : Fin J → ℝ := fun j => (S_cell j).sum (fun i => ((B ^ R) i i).re)
    let norm2 : (Fin N → ℂ) → ℝ := fun v => Finset.univ.sum (fun i => ‖v i‖ ^ 2)
    let pair : Fin J → ℂ := fun j =>
      Finset.univ.sum (fun i => Finset.univ.sum (fun k => star (f j i) * A i k * h j k))
    ((Finset.univ : Finset (Fin J)).sum (fun j => ‖pair j‖)) ^ (2 * R) ≤
      (((Finset.univ : Finset (Fin J)).sum (fun j => norm2 (h j))) ^ R) *
        (((Finset.univ : Finset (Fin J)).sum (fun j => norm2 (f j))) ^ (R - 1)) *
        ((Finset.univ : Finset (Fin J)).sum (fun j => t_tr j * norm2 (f j))))

/-- Named alias for `Task04Stmt` (`L-goldbach-ms03-disk-phase-lift-and-slope-cell-spectral-holder`). -/
abbrev CommunityDiskPhaseLiftAndSlopeCellSpectralHolderStmt : Prop := Task04Stmt

/-- Exact statement of `L-goldbach-ms03-unit-sobolev-and-sparse-dirichlet-supremum` (`Unit-Interval Sobolev L^infty-H^1 Inequality and 1-Separated Sparse Dirichlet Polynomial Mean-Square Bound`).
Live URL: `https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-ms03-unit-sobolev-and-sparse-dirichlet-supremum`
Upstream community module: `Conjectures.Goldbach.Ms03UnitSobolevAndSparseDirichletSupremum`. -/
def Task05Stmt : Prop :=
  letI := Classical.propDecidable;
  (∀ (F : ℝ → ℂ) (a t0 : ℝ),
    ContDiff ℝ 1 F → a ≤ t0 → t0 ≤ a + 1 →
    ‖F t0‖ ^ 2 ≤
      2 * intervalIntegral (fun t : ℝ => ‖F t‖ ^ 2 + ‖deriv F t‖ ^ 2)
        a (a + 1) MeasureTheory.volume) ∧
  (∃ C_mv : ℝ, 0 < C_mv ∧
    ∀ (N : ℕ) (a : ℕ → ℂ) (T0 : ℝ) (T_pts : Finset ℝ) (t_star : ℝ → ℝ),
      2 ≤ N → 0 ≤ T0 →
      (∀ x ∈ T_pts, -T0 ≤ x ∧ x ≤ T0 ∧ x ≤ t_star x ∧ t_star x ≤ x + 1) →
      (∀ x ∈ T_pts, ∀ y ∈ T_pts, x ≠ y → 1 ≤ |x - y|) →
      let P_dir : ℝ → ℂ := fun t =>
        (Finset.Icc 1 N).sum (fun n =>
          a n * Complex.exp (((t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I))
      T_pts.sum (fun x => ‖P_dir (t_star x)‖ ^ 2) ≤
        C_mv * (T0 + 1 + (N : ℝ)) * (1 + (Real.log (N : ℝ)) ^ 2) *
          ((Finset.Icc 1 N).sum (fun n => ‖a n‖ ^ 2)))

/-- Named alias for `Task05Stmt` (`L-goldbach-ms03-unit-sobolev-and-sparse-dirichlet-supremum`). -/
abbrev CommunityUnitSobolevAndSparseDirichletSupremumStmt : Prop := Task05Stmt

/-- Exact statement of `L-goldbach-ms03-weighted-bonferroni-and-two-class-ap-sieve` (`Weighted Elementary Symmetric Bonferroni Sandwich and Two-Forbidden-Class Short-Interval AP Sieve`).
Live URL: `https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-ms03-weighted-bonferroni-and-two-class-ap-sieve`
Upstream community module: `Conjectures.Goldbach.Ms03WeightedBonferroniAndTwoClassApSieve`. -/
def Task06Stmt : Prop :=
  letI := Classical.propDecidable;
  (∀ (P : Finset ℕ) (x : ℕ → ℝ) (m : ℕ),
    (∀ p ∈ P, 0 ≤ x p ∧ x p ≤ 1) →
    let e_sym : ℕ → ℝ := fun k => (P.powersetCard k).sum (fun I => I.prod x)
    let S_alt : ℕ → ℝ := fun M => (Finset.Icc 0 M).sum (fun k => (-1 : ℝ) ^ k * e_sym k)
    P.prod (fun p => 1 - x p) ≤ S_alt (2 * m) ∧
    S_alt (2 * m + 1) ≤ P.prod (fun p => 1 - x p) ∧
    |S_alt m - P.prod (fun p => 1 - x p)| ≤ e_sym (m + 1) ∧
    e_sym (m + 1) ≤ ((P.sum x) ^ (m + 1)) / (Nat.factorial (m + 1) : ℝ)) ∧
  (∀ (M l m : ℕ) (n0 h : ℤ) (P : Finset ℕ) (d1 d2 : ℕ → ℝ),
    1 ≤ M → 1 ≤ l → h ≠ 0 →
    (∀ p ∈ P, p.Prime ∧ ¬ ((p : ℤ) ∣ h) ∧ ¬ (p ∣ l)) →
    (∀ p ∈ P, 0 ≤ d1 p ∧ d1 p ≤ 1 ∧ 0 ≤ d2 p ∧ d2 p ≤ 1) →
    let a_p : ℕ → ℝ := fun p => (d1 p + d2 p) / (p : ℝ)
    ((Finset.range M).sum (fun t =>
      P.prod (fun p =>
        1 - ((if (p : ℤ) ∣ (n0 + (t : ℤ) * (l : ℤ)) then d1 p else 0) +
             (if (p : ℤ) ∣ (n0 + (t : ℤ) * (l : ℤ) + h) then d2 p else 0))))) ≤
      (M : ℝ) * (P.prod (fun p => 1 - a_p p) +
        ((P.sum a_p) ^ (2 * m + 1)) / (Nat.factorial (2 * m + 1) : ℝ)) +
      (Finset.Icc 0 (2 * m)).sum (fun k => ((2 : ℝ) ^ k) * (Nat.choose P.card k : ℝ)))

/-- Named alias for `Task06Stmt` (`L-goldbach-ms03-weighted-bonferroni-and-two-class-ap-sieve`). -/
abbrev CommunityWeightedBonferroniAndTwoClassApSieveStmt : Prop := Task06Stmt

/-- Exact statement of `L-goldbach-ms03-shifted-legendre-sum-and-polylog-coleman-vk` (`Exact Shifted Legendre Character Correlation -1 and Arbitrary Polylog-Modulus Remote-Band VK Prime Sum`).
Live URL: `https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-ms03-shifted-legendre-sum-and-polylog-coleman-vk`
Upstream community module: `Conjectures.Goldbach.Ms03ShiftedLegendreSumAndPolylogColemanVk`. -/
def Task07Stmt : Prop :=
  letI := Classical.propDecidable;
  (∀ (r : ℕ) [NeZero r],
    r.Prime → 3 ≤ r →
    let leg : ZMod r → ℤ := fun x => if x = 0 then 0 else if IsSquare x then 1 else -1
    ((Finset.univ : Finset (ZMod r)).sum (fun n => leg n * leg (n + 1)) = -1) ∧
    (∀ X : ℕ, 1 ≤ X →
      |(1 / (X : ℝ)) *
        ((Finset.Icc (1 : ℕ) X).sum
          (fun n : ℕ => ((leg (n : ZMod r) * leg (((n + 1 : ℕ) : ZMod r)) : ℤ) : ℝ))) -
        (- 1 / (r : ℝ))| ≤ (r : ℝ) / (X : ℝ))) ∧
  (∀ C0 : ℝ, 0 < C0 →
    ∃ B : ℝ, 0 < B ∧
      Filter.Eventually (fun X : ℝ =>
        ∀ q : ℕ, 0 < q → (q : ℝ) ≤ (Real.log X) ^ C0 →
        ∀ (chi : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ X ^ 2 →
          chi ≠ 1 ∨ 2 * Real.log (Real.log X) ≤ |t| →
          ‖Finset.sum
              ((Nat.primesLE ⌊X / 2⌋₊).filter
                (fun p : ℕ => Real.exp ((Real.log X) ^ (3 / 4 : ℝ)) < (p : ℝ)))
              (fun p : ℕ =>
                (chi (p : ZMod q) *
                  Complex.exp (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I)) / (p : ℂ))‖ ≤ B)
        Filter.atTop)

/-- Named alias for `Task07Stmt` (`L-goldbach-ms03-shifted-legendre-sum-and-polylog-coleman-vk`). -/
abbrev CommunityShiftedLegendreSumAndPolylogColemanVkStmt : Prop := Task07Stmt

/-- Exact statement of `L-goldbach-ms03-private-prime-flip-and-short-window-lower-bound` (`Private-Prime Unit-Root Flip Isolation Principle and Short-Window DH(log log X)/(log X) Möbius Lower Bound`).
Live URL: `https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-ms03-private-prime-flip-and-short-window-lower-bound`
Upstream community module: `Conjectures.Goldbach.Ms03PrivatePrimeFlipAndShortWindowLowerBound`. -/
def Task08Stmt : Prop :=
  letI := Classical.propDecidable;
  (∀ (I S : Finset ℕ) (h : ℕ) (g f0 : ℕ → ℂ) (p_priv : ℕ → ℕ),
    S ⊆ I →
    (∀ n ∈ S, 1 ≤ n + h ∧ (p_priv n).Prime ∧ (p_priv n) ∣ (n + h)) →
    (∀ n ∈ S, ∀ m ∈ I, (p_priv n) ∣ (m + h) → m = n) →
    f0 1 = 1 → (∀ x y : ℕ, f0 (x * y) = f0 x * f0 y) →
    (∀ q : ℕ, q.Prime → ‖f0 q‖ = 1) →
    ∃ f : ℕ → ℂ,
      f 1 = 1 ∧ (∀ x y : ℕ, f (x * y) = f x * f y) ∧
      (∀ q : ℕ, q.Prime → ‖f q‖ = 1) ∧
      (∀ q : ℕ, q.Prime → q ∉ S.image p_priv → f q = f0 q) ∧
      S.sum (fun n => ‖g n‖) ≤ ‖I.sum (fun n => g n * f (n + h))‖) ∧
  (∀ D : ℝ, 0 < D →
    ∃ c_D : ℝ, 0 < c_D ∧
      Filter.Eventually (fun X : ℕ =>
        let L : ℝ := Real.log (X : ℝ)
        let H : ℕ := ⌊(X : ℝ) / (L ^ D)⌋₊
        ∃ f : ℕ → ℂ,
          f 1 = 1 ∧ (∀ a b : ℕ, f (a * b) = f a * f b) ∧
          (∀ p : ℕ, p.Prime → ‖f p‖ = 1) ∧
          c_D * (H : ℝ) * (Real.log L / L) ≤
            ‖(Finset.Ioc X (X + H)).sum
              (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ) * f (n + 1))‖)
        Filter.atTop)

/-- Named alias for `Task08Stmt` (`L-goldbach-ms03-private-prime-flip-and-short-window-lower-bound`). -/
abbrev CommunityPrivatePrimeFlipAndShortWindowLowerBoundStmt : Prop := Task08Stmt

end
end PolylogShortIntervalElliott.Community
