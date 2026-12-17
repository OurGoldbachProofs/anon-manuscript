import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
Exact pure-Mathlib statements matching the 8 live parallel community tasks for Manuscript 07
published on `https://www.goldbach.tech` (`desk: goldbach`, `route_id: pascadi-spectral-sieve`):

1. `L-goldbach-ms07-distinct-degree-two-admissible-bases-theorem` (`points_base = 300`, harvest module `Conjectures.Goldbach.Ms07DistinctDegreeTwoAdmissibleBasesTheorem`)
2. `L-goldbach-ms07-short-difference-archimedean-rotation-trap` (`points_base = 420`, harvest module `Conjectures.Goldbach.Ms07ShortDifferenceArchimedeanRotationTrap`)
3. `L-goldbach-ms07-dual-step-weight-and-degree-gap-phase-basis` (`points_base = 260`, harvest module `Conjectures.Goldbach.Ms07DualStepWeightAndDegreeGapPhaseBasis`)
4. `L-goldbach-ms07-sliding-window-integral-and-cell-mean-orthogonality` (`points_base = 320`, harvest module `Conjectures.Goldbach.Ms07SlidingWindowIntegralAndCellMeanOrthogonality`)
5. `L-goldbach-ms07-pigeonhole-32arc-powering-pretentious-bound` (`points_base = 260`, harvest module `Conjectures.Goldbach.Ms07Pigeonhole32arcPoweringPretentiousBound`)
6. `L-goldbach-ms07-signed-shift-valid-domain-variation-and-crt` (`points_base = 340`, harvest module `Conjectures.Goldbach.Ms07SignedShiftValidDomainVariationAndCrt`)
7. `L-goldbach-ms07-bernstein-mgf-and-even-taylor-moment-transfer` (`points_base = 320`, harvest module `Conjectures.Goldbach.Ms07BernsteinMgfAndEvenTaylorMomentTransfer`)
8. `L-goldbach-ms07-polynomial-root-covariance-and-gaussian-step` (`points_base = 280`, harvest module `Conjectures.Goldbach.Ms07PolynomialRootCovarianceAndGaussianStep`)

Every `Task0XStmt` definition below matches the published JSON `statement` string character-for-character
with zero `open` tokens, enabling drop-in replacement upon community proof harvest.
-/

namespace NonlinearPolynomialMultiplicativeLLT.Community

noncomputable section

/-- Exact statement of `L-goldbach-ms07-distinct-degree-two-admissible-bases-theorem` (`Distinct-Difference-Degree Polynomial Family Exact Two-Admissible-Bases Structure Theorem`).
Live URL: `https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-ms07-distinct-degree-two-admissible-bases-theorem`
Upstream community module: `Conjectures.Goldbach.Ms07DistinctDegreeTwoAdmissibleBasesTheorem`. -/
def Task01Stmt : Prop :=
  letI := Classical.propDecidable;
  ∀ (k : ℕ) (P : Fin (k + 1) → Polynomial ℤ),
    1 ≤ k →
    Function.Injective P →
    P 0 = 0 →
    (∀ i : Fin (k + 1), (P i).coeff 0 = 0) →
    let D : ℕ := (Finset.univ : Finset (Fin (k + 1))).sup (fun i => (P i).natDegree)
    let isAdmBase : Fin (k + 1) → Prop := fun b =>
      ∀ i1 i2 : Fin (k + 1), i1 ≠ b → i2 ≠ b → i1 ≠ i2 →
        (P i1 - P b).natDegree ≠ (P i2 - P b).natDegree
    let isFullScale : Fin (k + 1) → Prop := fun j =>
      ∀ i : Fin (k + 1), i ≠ j → (P j - P i).natDegree = D
    let admSet : Finset (Fin (k + 1)) :=
      (Finset.univ : Finset (Fin (k + 1))).filter isAdmBase
    admSet.Nonempty →
      admSet.card = 2 ∧
      ∀ j : Fin (k + 1),
        (∃ b ∈ admSet, b ≠ j) ∧
        (∀ b ∈ admSet, b ≠ j → ((P j - P b).natDegree = D ↔ isFullScale j))

/-- Named alias for `Task01Stmt` (`L-goldbach-ms07-distinct-degree-two-admissible-bases-theorem`). -/
abbrev CommunityDistinctDegreeTwoAdmissibleBasesTheoremStmt : Prop := Task01Stmt

/-- Exact statement of `L-goldbach-ms07-short-difference-archimedean-rotation-trap` (`Sub-Maximal Difference Degree Archimedean Rotation Counterexample and Non-Decay Asymptotic`).
Live URL: `https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-ms07-short-difference-archimedean-rotation-trap`
Upstream community module: `Conjectures.Goldbach.Ms07ShortDifferenceArchimedeanRotationTrap`. -/
def Task02Stmt : Prop :=
  letI := Classical.propDecidable;
  ∀ (k : ℕ) (P : Fin (k + 1) → Polynomial ℤ) (i0 j0 : Fin (k + 1)),
    1 ≤ k → i0 ≠ j0 →
    Function.Injective P →
    P 0 = 0 →
    (∀ i : Fin (k + 1), (P i).coeff 0 = 0) →
    let D : ℕ := (Finset.univ : Finset (Fin (k + 1))).sup (fun i => (P i).natDegree)
    2 ≤ D → (P i0 - P j0).natDegree < D →
    let C0 : ℕ :=
      16 + 2 * ((Finset.univ : Finset (Fin (k + 1))).sum (fun i =>
        (Finset.Icc 0 D).sum (fun a => ((P i).coeff a).natAbs)))
    let kappa : ℝ := (1 - ((P i0 - P j0).natDegree : ℝ) / (D : ℝ)) / 2
    let M_of : ℕ → ℕ := fun N => ⌊(N : ℝ) ^ (1 / (D : ℝ))⌋₊
    let V_dom : ℕ → Finset (ℕ × ℕ) := fun N =>
      ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 (M_of N))).filter (fun xy =>
        ∀ l : Fin (k + 1), 1 ≤ (xy.1 : ℤ) + (P l).eval (xy.2 : ℤ))
    let nu : ℕ → ℝ := fun N => ((V_dom N).card : ℝ) / (((N * M_of N : ℕ) : ℝ))
    (∃ nu0 : ℝ, 0 < nu0 ∧ Filter.Eventually (fun N : ℕ => nu0 ≤ nu N) Filter.atTop) ∧
    (∃ C_err : ℝ, 0 < C_err ∧
      Filter.Eventually (fun N : ℕ =>
        let X : ℕ := C0 * N
        let t : ℝ := (Real.log (X : ℝ)) ^ 2
        let v_rot : Fin (k + 1) → ℤ → ℂ := fun l n =>
          if 1 ≤ n ∧ n ≤ (X : ℤ) then
            if l = i0 then
              Complex.exp (((t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)
            else if l = j0 then
              Complex.exp (((- t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)
            else 1
          else 0
        ‖(1 / ((((N * M_of N : ℕ) : ℝ) : ℂ))) *
            ((Finset.Icc 1 N).sum (fun x =>
              (Finset.Icc 1 (M_of N)).sum (fun y =>
                (Finset.univ : Finset (Fin (k + 1))).prod
                  (fun l => v_rot l ((x : ℤ) + (P l).eval (y : ℤ)))))) -
          ((nu N : ℝ) : ℂ)‖ ≤
          C_err * (1 + t) * ((N : ℝ) ^ (- kappa)))
        Filter.atTop)

/-- Named alias for `Task02Stmt` (`L-goldbach-ms07-short-difference-archimedean-rotation-trap`). -/
abbrev CommunityShortDifferenceArchimedeanRotationTrapStmt : Prop := Task02Stmt

/-- Exact statement of `L-goldbach-ms07-dual-step-weight-and-degree-gap-phase-basis` (`Bounded Step-Weight Dualization and Degree-Gap Polynomial Phase x-Cancellation Basis Identity`).
Live URL: `https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-ms07-dual-step-weight-and-degree-gap-phase-basis`
Upstream community module: `Conjectures.Goldbach.Ms07DualStepWeightAndDegreeGapPhaseBasis`. -/
def Task03Stmt : Prop :=
  letI := Classical.propDecidable;
  (∀ (M : ℕ) (H w : ℕ → ℂ) (delta : ℝ),
    1 ≤ M → 0 ≤ delta →
    (∀ y ∈ Finset.Icc 1 M, ‖H y‖ ≤ 1 ∧ ‖w y‖ ≤ 1) →
    delta ≤ ‖(1 / (M : ℂ)) * ((Finset.Icc 1 M).sum (fun y => w y * H y))‖ →
    let theta : ℕ → ℂ := fun y => star (H y)
    (∀ y ∈ Finset.Icc 1 M, ‖theta y‖ ≤ 1) ∧
    delta ^ 2 ≤ (1 / (M : ℝ)) * ((Finset.Icc 1 M).sum (fun y => (theta y * H y).re))) ∧
  (∀ (D : ℕ) (Q : Fin (D + 1) → Polynomial ℝ) (R : Polynomial ℝ),
    1 ≤ D →
    Q 0 = 0 →
    (∀ i : Fin (D + 1), 1 ≤ i.val →
      (Q i).natDegree = i.val ∧ (Q i).leadingCoeff ≠ 0 ∧ (Q i).coeff 0 = 0) →
    R.natDegree ≤ D →
    ∃! beta : Fin (D + 1) → ℝ,
      (Finset.univ : Finset (Fin (D + 1))).sum beta = 0 ∧
      (∀ y : ℝ,
        R.eval y - R.eval 0 =
          (((Finset.univ : Finset (Fin (D + 1))).filter (fun i => 1 ≤ i.val)).sum
            (fun i => beta i * (Q i).eval y))) ∧
      (∀ x y : ℝ,
        ((Finset.univ : Finset (Fin (D + 1))).prod (fun i =>
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            (((beta i * (x + (Q i).eval y)) : ℝ) : ℂ)))) =
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            (((R.eval y - R.eval 0) : ℝ) : ℂ))))

/-- Named alias for `Task03Stmt` (`L-goldbach-ms07-dual-step-weight-and-degree-gap-phase-basis`). -/
abbrev CommunityDualStepWeightAndDegreeGapPhaseBasisStmt : Prop := Task03Stmt

/-- Exact statement of `L-goldbach-ms07-sliding-window-integral-and-cell-mean-orthogonality` (`Continuous Sliding-Window Integral Decomposition and Arithmetic-Progression Cell-Mean Orthogonality Bound`).
Live URL: `https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-ms07-sliding-window-integral-and-cell-mean-orthogonality`
Upstream community module: `Conjectures.Goldbach.Ms07SlidingWindowIntegralAndCellMeanOrthogonality`. -/
def Task04Stmt : Prop :=
  letI := Classical.propDecidable;
  (∀ (H U X : ℕ) (a : ℕ → ℂ),
    1 ≤ H → H < U → U ≤ X →
    (∀ n : ℕ, ‖a n‖ ≤ 1) →
    ‖(1 / (X : ℂ)) * ((Finset.Icc 1 U).sum a) -
      (1 / ((((H * X : ℕ) : ℝ) : ℂ))) *
        intervalIntegral
          (fun u : ℝ =>
            (((Finset.Icc (1 : ℕ) U).filter
              (fun n : ℕ => u < (n : ℝ) ∧ (n : ℝ) ≤ u + (H : ℝ))).sum a))
          0 (((U - H : ℕ) : ℝ)) MeasureTheory.volume‖ ≤
      (2 * (H : ℝ)) / (X : ℝ)) ∧
  (∀ (U q H : ℕ) (cells : Finset (Finset ℕ)) (v phi : ℕ → ℂ) (L_lip : ℝ),
    1 ≤ U → 1 ≤ q → 0 ≤ L_lip →
    cells.biUnion (fun C => C) = Finset.Icc 1 U →
    (∀ C ∈ cells, C.Nonempty) →
    (∀ C1 ∈ cells, ∀ C2 ∈ cells, C1 ≠ C2 → Disjoint C1 C2) →
    (∀ C ∈ cells, ∀ a ∈ C, ∀ b ∈ C, a % q = b % q ∧ |((a : ℤ) - (b : ℤ))| ≤ (H : ℤ)) →
    (∀ n ∈ Finset.Icc 1 U, ‖v n‖ ≤ 1) →
    (∀ a b : ℕ, a % q = b % q →
      ‖phi a - phi b‖ ≤ L_lip * ((|((a : ℤ) - (b : ℤ))| : ℤ) : ℝ) / (q : ℝ)) →
    let Lv : ℕ → ℂ := fun n =>
      (cells.filter (fun C => n ∈ C)).sum (fun C => (1 / (C.card : ℂ)) * C.sum v)
    let g : ℕ → ℂ := fun n => (v n - Lv n) / 2
    (∀ n ∈ Finset.Icc 1 U, ‖g n‖ ≤ 1) ∧
    (∀ C ∈ cells, C.sum g = 0) ∧
    ‖(Finset.Icc 1 U).sum (fun n => g n * phi n)‖ ≤
      (U : ℝ) * L_lip * ((H : ℝ) / (q : ℝ)))

/-- Named alias for `Task04Stmt` (`L-goldbach-ms07-sliding-window-integral-and-cell-mean-orthogonality`). -/
abbrev CommunitySlidingWindowIntegralAndCellMeanOrthogonalityStmt : Prop := Task04Stmt

/-- Exact statement of `L-goldbach-ms07-pigeonhole-32arc-powering-pretentious-bound` (`Dirichlet 32-Arc Pigeonhole Alignment and Powered Pretentious Distance Transfer Covering Zero Values`).
Live URL: `https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-ms07-pigeonhole-32arc-powering-pretentious-bound`
Upstream community module: `Conjectures.Goldbach.Ms07Pigeonhole32arcPoweringPretentiousBound`. -/
def Task05Stmt : Prop :=
  letI := Classical.propDecidable;
  (∀ alpha : ℝ,
    ∃ a : ℕ, 1 ≤ a ∧ a ≤ 32 ∧
      |(a : ℝ) * alpha - ((⌊(a : ℝ) * alpha + (1 / 2 : ℝ)⌋ : ℤ) : ℝ)| ≤ 1 / 32) ∧
  (∀ (z w : ℂ) (a : ℕ), ‖z‖ ≤ 1 → ‖w‖ ≤ 1 → ‖z ^ a - w ^ a‖ ≤ (a : ℝ) * ‖z - w‖) ∧
  (∀ (P : Finset ℕ) (z : ℕ → ℂ) (alpha : ℝ) (a : ℕ),
    (∀ p ∈ P, 1 ≤ p) →
    (∀ p ∈ P, z p = 0 ∨ ‖z p‖ = 1) →
    1 ≤ a →
    let e_alpha : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (alpha : ℂ))
    let D_cand : ℝ := P.sum (fun p => (1 - (e_alpha * star (z p)).re) / (p : ℝ))
    P.sum (fun p => (1 - ((z p) ^ a).re) / (p : ℝ)) ≤
      2 * ((a : ℝ) ^ 2) * D_cand +
        2 * (1 - Real.cos (2 * Real.pi * (a : ℝ) * alpha)) * (P.sum (fun p => 1 / (p : ℝ))))

/-- Named alias for `Task05Stmt` (`L-goldbach-ms07-pigeonhole-32arc-powering-pretentious-bound`). -/
abbrev CommunityPigeonhole32arcPoweringPretentiousBoundStmt : Prop := Task05Stmt

/-- Exact statement of `L-goldbach-ms07-signed-shift-valid-domain-variation-and-crt` (`Signed Polynomial-Shift Valid Domain Row-Length Formula, Total Variation and 2D Mod-q Periodic Discrepancy`).
Live URL: `https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-ms07-signed-shift-valid-domain-variation-and-crt`
Upstream community module: `Conjectures.Goldbach.Ms07SignedShiftValidDomainVariationAndCrt`. -/
def Task06Stmt : Prop :=
  letI := Classical.propDecidable;
  ∀ (k N M : ℕ) (P : Fin (k + 1) → Polynomial ℤ),
    1 ≤ k → 1 ≤ N → 1 ≤ M →
    P 0 = 0 →
    let V : Finset (ℕ × ℕ) :=
      ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 M)).filter (fun xy =>
        ∀ i : Fin (k + 1), 1 ≤ (xy.1 : ℤ) + (P i).eval (xy.2 : ℤ))
    let l_row : ℕ → ℕ := fun y =>
      ((Finset.Icc 1 N).filter (fun x =>
        ∀ i : Fin (k + 1), 1 ≤ (x : ℤ) + (P i).eval (y : ℤ))).card
    let m_neg : ℕ → ℕ := fun y =>
      (Finset.univ : Finset (Fin (k + 1))).sup (fun i => (- (P i).eval (y : ℤ)).toNat)
    (∀ y : ℕ, l_row y = N - min N (m_neg y)) ∧
    (V.card = (Finset.Icc 1 M).sum l_row) ∧
    (((Finset.Ico 1 M).sum (fun y => |((l_row (y + 1) : ℤ) - (l_row y : ℤ))|)) ≤
      (Finset.univ : Finset (Fin (k + 1))).sum (fun i =>
        (Finset.Ico 1 M).sum (fun y => |(P i).eval (((y + 1 : ℕ) : ℤ)) - (P i).eval (y : ℤ)|))) ∧
    (∀ (q : ℕ) [NeZero q] (G : ℤ × ℤ → ℂ) (B_G : ℝ),
      0 ≤ B_G →
      (∀ z : ℤ × ℤ, ‖G z‖ ≤ B_G) →
      (∀ x y u v : ℤ, Int.ModEq (q : ℤ) x u → Int.ModEq (q : ℤ) y v → G (x, y) = G (u, v)) →
      let G_bar : ℂ :=
        (1 / (((q : ℝ) ^ 2 : ℝ) : ℂ)) *
          (Finset.univ : Finset (ZMod q × ZMod q)).sum
            (fun z => G ((z.1.val : ℤ), (z.2.val : ℤ)))
      ‖V.sum (fun xy => G ((xy.1 : ℤ), (xy.2 : ℤ))) - (V.card : ℂ) * G_bar‖ ≤
        (2 * (q : ℝ) *
          ((M : ℝ) + (l_row M : ℝ) +
            (((Finset.Ico 1 M).sum (fun y => |((l_row (y + 1) : ℤ) - (l_row y : ℤ))|) : ℤ) : ℝ))) *
          B_G)

/-- Named alias for `Task06Stmt` (`L-goldbach-ms07-signed-shift-valid-domain-variation-and-crt`). -/
abbrev CommunitySignedShiftValidDomainVariationAndCrtStmt : Prop := Task06Stmt

/-- Exact statement of `L-goldbach-ms07-bernstein-mgf-and-even-taylor-moment-transfer` (`Bounded-Variable Bernstein MGF Inequality, Unitary Taylor Remainder and Even-Moment Characteristic Transfer`).
Live URL: `https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-ms07-bernstein-mgf-and-even-taylor-moment-transfer`
Upstream community module: `Conjectures.Goldbach.Ms07BernsteinMgfAndEvenTaylorMomentTransfer`. -/
def Task07Stmt : Prop :=
  letI := Classical.propDecidable;
  (∀ (m : ℕ) (prob Z : Fin m → ℝ) (B0 s : ℝ),
    0 < B0 → 0 ≤ s → s * B0 < 3 →
    (∀ i : Fin m, 0 ≤ prob i ∧ |Z i| ≤ B0) →
    (Finset.univ : Finset (Fin m)).sum prob = 1 →
    (Finset.univ : Finset (Fin m)).sum (fun i => prob i * Z i) = 0 →
    let v : ℝ := (Finset.univ : Finset (Fin m)).sum (fun i => prob i * ((Z i) ^ 2))
    (Finset.univ : Finset (Fin m)).sum (fun i => prob i * Real.exp (s * Z i)) ≤
      Real.exp ((s ^ 2 * v) / (2 * (1 - s * B0 / 3)))) ∧
  (∀ (u : ℝ) (r : ℕ),
    ‖Complex.exp ((u : ℂ) * Complex.I) -
      (Finset.range (2 * r)).sum
        (fun a => (((u : ℂ) * Complex.I) ^ a) / (Nat.factorial a : ℂ))‖ ≤
      (|u| ^ (2 * r)) / (Nat.factorial (2 * r) : ℝ)) ∧
  (∀ (m1 m2 r : ℕ) (p1 S1 : Fin m1 → ℝ) (p2 S2 : Fin m2 → ℝ) (eps_mom : ℝ),
    1 ≤ r → 0 ≤ eps_mom →
    (∀ i : Fin m1, 0 ≤ p1 i) → (Finset.univ : Finset (Fin m1)).sum p1 = 1 →
    (∀ j : Fin m2, 0 ≤ p2 j) → (Finset.univ : Finset (Fin m2)).sum p2 = 1 →
    (∀ a : ℕ, 1 ≤ a → a ≤ 2 * r →
      |((Finset.univ : Finset (Fin m1)).sum (fun i => p1 i * ((S1 i) ^ a))) -
       ((Finset.univ : Finset (Fin m2)).sum (fun j => p2 j * ((S2 j) ^ a)))| ≤ eps_mom) →
    ‖((Finset.univ : Finset (Fin m1)).sum
        (fun i => ((p1 i : ℝ) : ℂ) * Complex.exp ((S1 i : ℂ) * Complex.I))) -
     ((Finset.univ : Finset (Fin m2)).sum
        (fun j => ((p2 j : ℝ) : ℂ) * Complex.exp ((S2 j : ℂ) * Complex.I)))‖ ≤
      Real.exp 1 * eps_mom +
        2 * ((Finset.univ : Finset (Fin m2)).sum (fun j => p2 j * ((S2 j) ^ (2 * r)))) /
          (Nat.factorial (2 * r) : ℝ))

/-- Named alias for `Task07Stmt` (`L-goldbach-ms07-bernstein-mgf-and-even-taylor-moment-transfer`). -/
abbrev CommunityBernsteinMgfAndEvenTaylorMomentTransferStmt : Prop := Task07Stmt

/-- Exact statement of `L-goldbach-ms07-polynomial-root-covariance-and-gaussian-step` (`Mod-p Polynomial Root-Collision Covariance (rho_ij - 1)/p^2 and Characteristic Gaussian Step Bound`).
Live URL: `https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-ms07-polynomial-root-covariance-and-gaussian-step`
Upstream community module: `Conjectures.Goldbach.Ms07PolynomialRootCovarianceAndGaussianStep`. -/
def Task08Stmt : Prop :=
  letI := Classical.propDecidable;
  (∀ (p : ℕ) [NeZero p] (Pi Pj : Polynomial ℤ),
    p.Prime →
    let Pi_p : Polynomial (ZMod p) := Pi.map (Int.castRingHom (ZMod p))
    let Pj_p : Polynomial (ZMod p) := Pj.map (Int.castRingHom (ZMod p))
    let Di : ZMod p × ZMod p → ℝ := fun z => if z.1 + Pi_p.eval z.2 = 0 then 1 else 0
    let Dj : ZMod p × ZMod p → ℝ := fun z => if z.1 + Pj_p.eval z.2 = 0 then 1 else 0
    let rho_ij : ℕ :=
      ((Finset.univ : Finset (ZMod p)).filter (fun b => Pi_p.eval b = Pj_p.eval b)).card
    ((1 / ((p : ℝ) ^ 2)) * ((Finset.univ : Finset (ZMod p × ZMod p)).sum Di) = 1 / (p : ℝ)) ∧
    ((1 / ((p : ℝ) ^ 2)) *
      ((Finset.univ : Finset (ZMod p × ZMod p)).sum (fun z => Di z * Dj z)) =
      (rho_ij : ℝ) / ((p : ℝ) ^ 2)) ∧
    ((1 / ((p : ℝ) ^ 2)) *
      ((Finset.univ : Finset (ZMod p × ZMod p)).sum
        (fun z => (Di z - 1 / (p : ℝ)) * (Dj z - 1 / (p : ℝ)))) =
      ((rho_ij : ℝ) - 1) / ((p : ℝ) ^ 2)) ∧
    ((Pi - Pj).map (Int.castRingHom (ZMod p)) ≠ 0 →
      rho_ij ≤ (Pi - Pj).natDegree ∧
      |((rho_ij : ℝ) - 1) / ((p : ℝ) ^ 2)| ≤
        ((max 1 (Pi - Pj).natDegree : ℕ) : ℝ) / ((p : ℝ) ^ 2))) ∧
  (∀ (m : ℕ) (u w : Fin m → ℂ),
    (∀ i : Fin m, ‖u i‖ ≤ 1 ∧ ‖w i‖ ≤ 1) →
    ‖(Finset.univ : Finset (Fin m)).prod u - (Finset.univ : Finset (Fin m)).prod w‖ ≤
      (Finset.univ : Finset (Fin m)).sum (fun i => ‖u i - w i‖)) ∧
  (∀ (n : ℕ) (prob Z : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ prob i) →
    (Finset.univ : Finset (Fin n)).sum prob = 1 →
    (Finset.univ : Finset (Fin n)).sum (fun i => prob i * Z i) = 0 →
    let v : ℝ := (Finset.univ : Finset (Fin n)).sum (fun i => prob i * ((Z i) ^ 2))
    ‖((Finset.univ : Finset (Fin n)).sum
        (fun i => ((prob i : ℝ) : ℂ) * Complex.exp ((Z i : ℂ) * Complex.I))) -
      ((Real.exp (- v / 2) : ℝ) : ℂ)‖ ≤
      (1 / 6 : ℝ) * ((Finset.univ : Finset (Fin n)).sum (fun i => prob i * (|Z i| ^ 3))) +
        (1 / 8 : ℝ) * (v ^ 2))

/-- Named alias for `Task08Stmt` (`L-goldbach-ms07-polynomial-root-covariance-and-gaussian-step`). -/
abbrev CommunityPolynomialRootCovarianceAndGaussianStepStmt : Prop := Task08Stmt

end
end NonlinearPolynomialMultiplicativeLLT.Community
