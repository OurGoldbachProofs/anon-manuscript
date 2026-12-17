import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
Exact pure-Mathlib statements matching the 8 live parallel community tasks for Manuscript 02
published on `https://www.goldbach.tech` (`desk: goldbach`, `route_id: pascadi-spectral-sieve`):

1. `L-goldbach-ms02-zero-extended-cyclic-gowers-cube-and-poly-twist` (`points_base = 360`, harvest module `Conjectures.Goldbach.Ms02ZeroExtendedCyclicGowersCubeAndPolyTwist`)
2. `L-goldbach-ms02-pretentious-contraction-distance-triangle` (`points_base = 240`, harvest module `Conjectures.Goldbach.Ms02PretentiousContractionDistanceTriangle`)
3. `L-goldbach-ms02-adaptive-band-bonferroni-and-ramare-split` (`points_base = 280`, harvest module `Conjectures.Goldbach.Ms02AdaptiveBandBonferroniAndRamareSplit`)
4. `L-goldbach-ms02-abelian-four-corner-and-ap-abel-reduction` (`points_base = 320`, harvest module `Conjectures.Goldbach.Ms02AbelianFourCornerAndApAbelReduction`)
5. `L-goldbach-ms02-short-window-archimedean-twist-obstruction` (`points_base = 380`, harvest module `Conjectures.Goldbach.Ms02ShortWindowArchimedeanTwistObstruction`)
6. `L-goldbach-ms02-prime-power-defect-convolution-and-tail-bound` (`points_base = 340`, harvest module `Conjectures.Goldbach.Ms02PrimePowerDefectConvolutionAndTailBound`)
7. `L-goldbach-ms02-fp2-generalized-von-neumann-slot0-scale` (`points_base = 420`, harvest module `Conjectures.Goldbach.Ms02Fp2GeneralizedVonNeumannSlot0Scale`)
8. `L-goldbach-ms02-crt-box-tv-and-shared-pair-fp2-covariance` (`points_base = 320`, harvest module `Conjectures.Goldbach.Ms02CrtBoxTvAndSharedPairFp2Covariance`)

Every `Task0XStmt` definition below matches the published JSON `statement` string character-for-character
with zero `open` tokens, enabling drop-in replacement upon community proof harvest.
-/

namespace QuasipolynomialUsMultiplicative.Community

noncomputable section

/-- Exact statement of `L-goldbach-ms02-zero-extended-cyclic-gowers-cube-and-poly-twist` (`Zero-Extended Interval-to-Cyclic Oriented Gowers Cube Identity (R > 4H) and Polynomial Twist Invariance`).
Live URL: `https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-ms02-zero-extended-cyclic-gowers-cube-and-poly-twist`
Upstream community module: `Conjectures.Goldbach.Ms02ZeroExtendedCyclicGowersCubeAndPolyTwist`. -/
def Task01Stmt : Prop :=
  letI := Classical.propDecidable;
  ∀ (s H R : ℕ) [NeZero R],
    2 ≤ s → 1 ≤ H → 4 * H < R →
    let B : Finset (Fin s → Bool) := Finset.univ
    let Q_box : Finset (ℤ × (Fin s → ℤ)) :=
      (Finset.Icc 1 (H : ℤ) ×ˢ
        (Fintype.piFinset (fun _ : Fin s => Finset.Icc (-((H : ℤ) - 1)) ((H : ℤ) - 1)))).filter
        (fun nh => ∀ eps ∈ B,
          let pt : ℤ := nh.1 + Finset.univ.sum (fun i : Fin s => if eps i then nh.2 i else 0)
          1 ≤ pt ∧ pt ≤ (H : ℤ))
    let cubeInt : (ℕ → ℂ) → ℂ := fun v =>
      Q_box.sum (fun nh =>
        B.prod (fun eps =>
          let pt : ℕ := (nh.1 + Finset.univ.sum (fun i : Fin s => if eps i then nh.2 i else 0)).toNat
          let val : ℂ := v pt
          if Odd ((Finset.univ.filter (fun i : Fin s => eps i)).card) then star val else val))
    let cubeMod : (ZMod R → ℂ) → ℂ := fun w =>
      (Finset.univ : Finset (ZMod R)).sum (fun x =>
        (Finset.univ : Finset (Fin s → ZMod R)).sum (fun h =>
          B.prod (fun eps =>
            let val : ℂ := w (x + Finset.univ.sum (fun i : Fin s => if eps i then h i else 0))
            if Odd ((Finset.univ.filter (fun i : Fin s => eps i)).card) then star val else val)))
    (∀ v : ℕ → ℂ,
      let v0 : ZMod R → ℂ := fun x => if 1 ≤ x.val ∧ x.val ≤ H then v x.val else 0
      cubeInt v = cubeMod v0) ∧
    (∀ (v : ℕ → ℂ) (P : Polynomial ℝ),
      P.natDegree < s →
      let eP : ℕ → ℂ := fun n =>
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((P.eval (n : ℝ) : ℝ) : ℂ))
      cubeInt (fun n => v n * eP n) = cubeInt v)

/-- Named alias for `Task01Stmt` (`L-goldbach-ms02-zero-extended-cyclic-gowers-cube-and-poly-twist`). -/
abbrev CommunityZeroExtendedCyclicGowersCubeAndPolyTwistStmt : Prop := Task01Stmt

/-- Exact statement of `L-goldbach-ms02-pretentious-contraction-distance-triangle` (`Granville–Soundararajan Pretentious Distance Triangle Inequality for General Contractions`).
Live URL: `https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-ms02-pretentious-contraction-distance-triangle`
Upstream community module: `Conjectures.Goldbach.Ms02PretentiousContractionDistanceTriangle`. -/
def Task02Stmt : Prop :=
  letI := Classical.propDecidable;
  ∀ (S : Finset ℕ) (u v w : ℕ → ℂ),
    (∀ p ∈ S, 1 ≤ p) →
    (∀ p ∈ S, ‖u p‖ ≤ 1 ∧ ‖v p‖ ≤ 1 ∧ ‖w p‖ ≤ 1) →
    let D_sq : (ℕ → ℂ) → (ℕ → ℂ) → ℝ := fun a b =>
      S.sum (fun p => (1 - (a p * star (b p)).re) / (p : ℝ))
    0 ≤ D_sq u v ∧
    D_sq u v = D_sq v u ∧
    Real.sqrt (D_sq u w) ≤ Real.sqrt (D_sq u v) + Real.sqrt (D_sq v w) ∧
    D_sq u w ≤ 2 * D_sq u v + 2 * D_sq v w

/-- Named alias for `Task02Stmt` (`L-goldbach-ms02-pretentious-contraction-distance-triangle`). -/
abbrev CommunityPretentiousContractionDistanceTriangleStmt : Prop := Task02Stmt

/-- Exact statement of `L-goldbach-ms02-adaptive-band-bonferroni-and-ramare-split` (`Adaptive Prime-Band Even-Order Bonferroni Avoider Bound and Non-Complete-Multiplicative Ramaré Type II Split`).
Live URL: `https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-ms02-adaptive-band-bonferroni-and-ramare-split`
Upstream community module: `Conjectures.Goldbach.Ms02AdaptiveBandBonferroniAndRamareSplit`. -/
def Task03Stmt : Prop :=
  letI := Classical.propDecidable;
  ∀ (Z m : ℕ) (P_band : Finset ℕ),
    1 ≤ Z → (∀ p ∈ P_band, p.Prime) →
    let I : Finset ℕ := Finset.Ioc Z (2 * Z)
    let k_hit : ℕ → ℕ := fun n => (P_band.filter (fun p => p ∣ n)).card
    let S : ℝ := P_band.sum (fun p => 1 / (p : ℝ))
    let avoiders : Finset ℕ := I.filter (fun n => k_hit n = 0)
    ((avoiders.card : ℝ) ≤
      (Z : ℝ) * (P_band.prod (fun p => 1 - 1 / (p : ℝ)) +
        (Finset.Ioc (2 * m) P_band.card).sum (fun j => S ^ j / (Nat.factorial j : ℝ))) +
      (Finset.Icc 0 (2 * m)).sum (fun j => (Nat.choose P_band.card j : ℝ))) ∧
    (∀ (u F : ℕ → ℂ),
      (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → u (a * b) = u a * u b) →
      (∀ n : ℕ, 1 ≤ n → ‖u n‖ ≤ 1 ∧ ‖F n‖ ≤ 1) →
      let ramare : ℕ → ℂ := fun n =>
        (P_band.filter (fun p => p ∣ n)).sum
          (fun p => u p * (u (n / p) / (((1 + k_hit (n / p) : ℕ) : ℂ))))
      ‖I.sum (fun n => u n * F n) - I.sum (fun n => ramare n * F n)‖ ≤
        (avoiders.card : ℝ) +
          2 * (P_band.sum (fun p => ((I.filter (fun n => p ^ 2 ∣ n)).card : ℝ))))

/-- Named alias for `Task03Stmt` (`L-goldbach-ms02-adaptive-band-bonferroni-and-ramare-split`). -/
abbrev CommunityAdaptiveBandBonferroniAndRamareSplitStmt : Prop := Task03Stmt

/-- Exact statement of `L-goldbach-ms02-abelian-four-corner-and-ap-abel-reduction` (`Four-Corner Bilinear Polynomial Alternation, Double Cauchy–Schwarz Box Bound and Mod-M AP Abel Reduction`).
Live URL: `https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-ms02-abelian-four-corner-and-ap-abel-reduction`
Upstream community module: `Conjectures.Goldbach.Ms02AbelianFourCornerAndApAbelReduction`. -/
def Task04Stmt : Prop :=
  letI := Classical.propDecidable;
  (∀ (R1 : Polynomial ℝ) (a a' b b' : ℝ),
    R1.eval (a * b) - R1.eval (a' * b) - R1.eval (a * b') + R1.eval (a' * b') =
      (Finset.Icc 1 R1.natDegree).sum
        (fun j => R1.coeff j * (a ^ j - (a') ^ j) * (b ^ j - (b') ^ j))) ∧
  (∀ (U V : Finset ℕ) (alpha beta : ℕ → ℂ) (K : ℕ × ℕ → ℂ),
    (∀ a ∈ U, ‖alpha a‖ ≤ 1) → (∀ b ∈ V, ‖beta b‖ ≤ 1) →
    ‖U.sum (fun a => V.sum (fun b => alpha a * beta b * K (a, b)))‖ ^ 4 ≤
      ((U.card : ℝ) ^ 2) * ((V.card : ℝ) ^ 2) *
        (U.sum (fun a => U.sum (fun a' => V.sum (fun b => V.sum (fun b' =>
          (K (a, b) * star (K (a', b)) * star (K (a, b')) * K (a', b')).re)))))) ∧
  (∀ (Z M : ℕ) (a psi : ℕ → ℂ) (E : ℕ → ℝ) (A_max : ℝ),
    1 ≤ Z → 1 ≤ M → 0 ≤ A_max →
    (∀ n : ℕ, psi (n + M) = psi n ∧ ‖psi n‖ ≤ 1) →
    (∀ (n0 K_len : ℕ), Z + 1 ≤ n0 → n0 + K_len * M ≤ 2 * Z →
      ‖(Finset.Icc 0 K_len).sum (fun k => a (n0 + k * M))‖ ≤ A_max) →
    let V_E : ℝ := (Finset.Ico (Z + 1) (2 * Z)).sum (fun n => |E (n + 1) - E n|)
    ‖(Finset.Icc (Z + 1) (2 * Z)).sum
      (fun n => a n * psi n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (E n : ℂ)))‖ ≤
      (M : ℝ) * (1 + 2 * Real.pi * V_E) * A_max)

/-- Named alias for `Task04Stmt` (`L-goldbach-ms02-abelian-four-corner-and-ap-abel-reduction`). -/
abbrev CommunityAbelianFourCornerAndApAbelReductionStmt : Prop := Task04Stmt

/-- Exact statement of `L-goldbach-ms02-short-window-archimedean-twist-obstruction` (`Short-Window Archimedean Twist Obstruction f_X(n) = n^{2iX^2} via Taylor Alignment and Cyclic Fejér Kernel`).
Live URL: `https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-ms02-short-window-archimedean-twist-obstruction`
Upstream community module: `Conjectures.Goldbach.Ms02ShortWindowArchimedeanTwistObstruction`. -/
def Task05Stmt : Prop :=
  letI := Classical.propDecidable;
  ∀ (s : ℕ) (C : ℝ),
    3 ≤ s → 0 < C →
    ∃ (eta : ℝ) (X0 : ℕ), 0 < eta ∧ 16 ≤ X0 ∧
      ∀ (X x H : ℕ),
        X0 ≤ X → X ≤ x → x ≤ 2 * X → 1 ≤ H →
        (H : ℝ) ≤ C * (X : ℝ) ^ (1 - (2 : ℝ) / (s : ℝ)) →
        ∃ P : Polynomial ℝ, P.natDegree < s ∧
          eta * (H : ℝ) ≤
            ‖(Finset.Icc (x + 1) (x + H)).sum (fun n =>
              Complex.exp (((2 * ((X : ℝ) ^ 2) * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I) *
                Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((P.eval (n : ℝ) : ℝ) : ℂ)))‖

/-- Named alias for `Task05Stmt` (`L-goldbach-ms02-short-window-archimedean-twist-obstruction`). -/
abbrev CommunityShortWindowArchimedeanTwistObstructionStmt : Prop := Task05Stmt

/-- Exact statement of `L-goldbach-ms02-prime-power-defect-convolution-and-tail-bound` (`Ordinary-to-Complete Multiplicative Prime-Power Defect Factorization g = b * h and W^{-1/4} Tail Decay`).
Live URL: `https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-ms02-prime-power-defect-convolution-and-tail-bound`
Upstream community module: `Conjectures.Goldbach.Ms02PrimePowerDefectConvolutionAndTailBound`. -/
def Task06Stmt : Prop :=
  letI := Classical.propDecidable;
  ∃ C_h : ℝ, 0 < C_h ∧
    ∀ (g b : ℕ → ℂ),
      g 1 = 1 → b 1 = 1 →
      (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Nat.Coprime m n → g (m * n) = g m * g n) →
      (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → b (m * n) = b m * b n) →
      (∀ p : ℕ, p.Prime → b p = g p) →
      (∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ 1 ∧ ‖b n‖ ≤ 1) →
      let h : ℕ → ℂ := fun n =>
        if 1 ≤ n then
          n.primeFactors.prod (fun p =>
            let j : ℕ := n.factorization p
            g (p ^ j) - b p * g (p ^ (j - 1)))
        else 0
      (∀ p : ℕ, p.Prime → h p = 0) ∧
      (∀ n : ℕ, 1 ≤ n → (Nat.divisors n).sum (fun d => b (n / d) * h d) = g n) ∧
      (∀ N : ℕ, 1 ≤ N →
        (Finset.Icc 1 N).sum (fun n => ‖h n‖ * (n : ℝ) ^ (- (3 / 4 : ℝ))) ≤ C_h) ∧
      (∀ (N : ℕ) (W : ℝ), 1 ≤ N → 1 ≤ W →
        (((Finset.Icc (1 : ℕ) N).filter (fun d : ℕ => W < (d : ℝ))).sum
          (fun d : ℕ => ‖h d‖ / (d : ℝ))) ≤
          C_h * W ^ (- (1 / 4 : ℝ)))

/-- Named alias for `Task06Stmt` (`L-goldbach-ms02-prime-power-defect-convolution-and-tail-bound`). -/
abbrev CommunityPrimePowerDefectConvolutionAndTailBoundStmt : Prop := Task06Stmt

/-- Exact statement of `L-goldbach-ms02-fp2-generalized-von-neumann-slot0-scale` (`Weighted F_p^2 Generalized von Neumann Inequality for Free-Difference Progressions Retaining Slot-0 Scale [N]`).
Live URL: `https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-ms02-fp2-generalized-von-neumann-slot0-scale`
Upstream community module: `Conjectures.Goldbach.Ms02Fp2GeneralizedVonNeumannSlot0Scale`. -/
def Task07Stmt : Prop :=
  letI := Classical.propDecidable;
  ∀ k : ℕ, 2 ≤ k →
    ∃ C_k : ℝ, 0 < C_k ∧
      ∀ (N : ℕ) (w : ℕ → ℂ) (v : Fin k → ℕ → ℂ) (i : Fin k),
        1 ≤ N →
        (∀ n : ℕ, ‖w n‖ ≤ 1) →
        (∀ (j : Fin k) (n : ℕ), ‖v j n‖ ≤ 1) →
        let H_i : ℕ := if i.val = 0 then N else k * N
        let B : Finset (Fin k → Bool) := Finset.univ
        let Q_i : Finset (ℤ × (Fin k → ℤ)) :=
          (Finset.Icc 1 (H_i : ℤ) ×ˢ
            (Fintype.piFinset (fun _ : Fin k => Finset.Icc (-((H_i : ℤ) - 1)) ((H_i : ℤ) - 1)))).filter
            (fun nh => ∀ eps ∈ B,
              let pt : ℤ := nh.1 + Finset.univ.sum (fun r : Fin k => if eps r then nh.2 r else 0)
              1 ≤ pt ∧ pt ≤ (H_i : ℤ))
        let U_pow : ℝ :=
          ((1 / (Q_i.card : ℝ)) *
            (Q_i.sum (fun nh =>
              (B.prod (fun eps =>
                let pt : ℕ := (nh.1 + Finset.univ.sum (fun r : Fin k => if eps r then nh.2 r else 0)).toNat
                let val : ℂ := v i pt
                if Odd ((Finset.univ.filter (fun r : Fin k => eps r)).card) then star val else val)).re)))
        let A_kor : ℂ :=
          (1 / (((N : ℝ) ^ 2 : ℝ) : ℂ)) *
            (Finset.Icc 1 N).sum (fun x =>
              (Finset.Icc 1 N).sum (fun d =>
                w d * Finset.univ.prod (fun j : Fin k => v j (x + j.val * d))))
        ‖A_kor‖ ^ (2 ^ k) ≤ C_k * U_pow

/-- Named alias for `Task07Stmt` (`L-goldbach-ms02-fp2-generalized-von-neumann-slot0-scale`). -/
abbrev CommunityFp2GeneralizedVonNeumannSlot0ScaleStmt : Prop := Task07Stmt

/-- Exact statement of `L-goldbach-ms02-crt-box-tv-and-shared-pair-fp2-covariance` (`2D Box vs Modulo-q CRT Discrepancy Bound and Shared-Pair F_p^2 Progression Covariance Orthogonality`).
Live URL: `https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-ms02-crt-box-tv-and-shared-pair-fp2-covariance`
Upstream community module: `Conjectures.Goldbach.Ms02CrtBoxTvAndSharedPairFp2Covariance`. -/
def Task08Stmt : Prop :=
  letI := Classical.propDecidable;
  (∀ (N q : ℕ) [NeZero q] (Phi : ℤ × ℤ → ℂ) (M : ℝ),
    1 ≤ N → 0 ≤ M →
    (∀ z : ℤ × ℤ, ‖Phi z‖ ≤ M) →
    (∀ x y u v : ℤ, Int.ModEq (q : ℤ) x u → Int.ModEq (q : ℤ) y v → Phi (x, y) = Phi (u, v)) →
    ‖(1 / (((N : ℝ) ^ 2 : ℝ) : ℂ)) *
        (Finset.Icc 1 N).sum (fun x => (Finset.Icc 1 N).sum (fun d => Phi ((x : ℤ), (d : ℤ)))) -
      (1 / (((q : ℝ) ^ 2 : ℝ) : ℂ)) *
        (Finset.univ : Finset (ZMod q × ZMod q)).sum (fun z => Phi ((z.1.val : ℤ), (z.2.val : ℤ)))‖ ≤
      ((q : ℝ) / (N : ℝ)) * M) ∧
  (∀ (p k : ℕ) [NeZero p] (t : Fin k → ℝ),
    p.Prime → 2 ≤ k → k < p →
    let Z_p : ZMod p × ZMod p → ℝ := fun z =>
      Finset.univ.sum (fun j : Fin k =>
        t j * ((if z.1 + (j.val : ZMod p) * z.2 = 0 then (1 : ℝ) else 0) - 1 / (p : ℝ)))
    (Finset.univ : Finset (ZMod p × ZMod p)).sum Z_p = 0 ∧
    (1 / ((p : ℝ) ^ 2)) * (Finset.univ : Finset (ZMod p × ZMod p)).sum (fun z => (Z_p z) ^ 2) =
      (1 / (p : ℝ) - 1 / ((p : ℝ) ^ 2)) * (Finset.univ.sum (fun j : Fin k => (t j) ^ 2)))

/-- Named alias for `Task08Stmt` (`L-goldbach-ms02-crt-box-tv-and-shared-pair-fp2-covariance`). -/
abbrev CommunityCrtBoxTvAndSharedPairFp2CovarianceStmt : Prop := Task08Stmt

end
end QuasipolynomialUsMultiplicative.Community
