import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
Exact pure-Mathlib statements matching the 8 live parallel community tasks for Manuscript 05
published on `https://www.goldbach.tech` (`desk: goldbach`, `route_id: pascadi-spectral-sieve`):

1. `L-goldbach-ms05-tilted-padding-sinc-squared-collision-bound` (`points_base = 300`, harvest module `Conjectures.Goldbach.Ms05TiltedPaddingSincSquaredCollisionBound`)
2. `L-goldbach-ms05-centered-dilation-sign-and-four-form-survival` (`points_base = 220`, harvest module `Conjectures.Goldbach.Ms05CenteredDilationSignAndFourFormSurvival`)
3. `L-goldbach-ms05-walsh-low-degree-truncation-rwise-independence` (`points_base = 320`, harvest module `Conjectures.Goldbach.Ms05WalshLowDegreeTruncationRwiseIndependence`)
4. `L-goldbach-ms05-high-rank-minor-cauchy-schwarz-elimination` (`points_base = 400`, harvest module `Conjectures.Goldbach.Ms05HighRankMinorCauchySchwarzElimination`)
5. `L-goldbach-ms05-minimal-witness-subcover-private-singletons` (`points_base = 200`, harvest module `Conjectures.Goldbach.Ms05MinimalWitnessSubcoverPrivateSingletons`)
6. `L-goldbach-ms05-independent-line-turn-forest-and-suffix-bound` (`points_base = 280`, harvest module `Conjectures.Goldbach.Ms05IndependentLineTurnForestAndSuffixBound`)
7. `L-goldbach-ms05-nonbacktracking-resolvent-spectral-transfer` (`points_base = 460`, harvest module `Conjectures.Goldbach.Ms05NonbacktrackingResolventSpectralTransfer`)
8. `L-goldbach-ms05-divisor-odd-part-split-and-ctau-bounds` (`points_base = 320`, harvest module `Conjectures.Goldbach.Ms05DivisorOddPartSplitAndCtauBounds`)

Every `Task0XStmt` definition below matches the published JSON `statement` string character-for-character
with zero `open` tokens, enabling drop-in replacement upon community proof harvest.
-/

namespace GaussianTwoPointElliott.Community

noncomputable section

/-- Exact statement of `L-goldbach-ms05-tilted-padding-sinc-squared-collision-bound` (`Sinc-Squared Concavity Lower Bound, Cosine Integral Identity and Tilted 5^omega Log-Norm Collision Inequality`).
Live URL: `https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-ms05-tilted-padding-sinc-squared-collision-bound`
Upstream community module: `Conjectures.Goldbach.Ms05TiltedPaddingSincSquaredCollisionBound`. -/
def Task01Stmt : Prop :=
  letI := Classical.propDecidable;
  let sinc1 : ℝ → ℝ := fun x => if x = 0 then 1 else Real.sin x / x
  (∀ x : ℝ, |x| ≤ 1 → (Real.sin 1) ^ 2 ≤ (sinc1 x) ^ 2) ∧
  (∀ x : ℝ,
    sinc1 x =
      (1 / 2 : ℝ) * intervalIntegral (fun u : ℝ => Real.cos (u * x)) (-1) 1 MeasureTheory.volume) ∧
  (∀ (Q_set : Finset ℕ),
    (∀ P ∈ Q_set, 5 ≤ P) →
    let phi : ℝ → ℝ := fun t =>
      Q_set.prod (fun P =>
        1 - (8 * (1 - Real.cos (t * Real.log (P : ℝ)))) / (5 * ((P : ℝ) + 4)))
    (∀ t : ℝ, 0 ≤ phi t ∧ phi t ≤ 1) ∧
    (∀ (m : ℕ) (prob Z : Fin m → ℝ),
      (∀ i : Fin m, 0 ≤ prob i) →
      (Finset.univ : Finset (Fin m)).sum prob = 1 →
      (∀ t : ℝ, |t| ≤ 2 →
        (Finset.univ : Finset (Fin m)).sum (fun i => prob i * Real.cos (t * Z i)) = phi t) →
      (((Finset.univ : Finset (Fin m)).filter (fun i => |Z i| ≤ 1)).sum prob) ≤
        (1 / (2 * ((Real.sin 1) ^ 2))) *
          intervalIntegral phi (-2) 2 MeasureTheory.volume))

/-- Named alias for `Task01Stmt` (`L-goldbach-ms05-tilted-padding-sinc-squared-collision-bound`). -/
abbrev CommunityTiltedPaddingSincSquaredCollisionBoundStmt : Prop := Task01Stmt

/-- Exact statement of `L-goldbach-ms05-centered-dilation-sign-and-four-form-survival` (`Centered Indicator Subset Expansion, Zero-Safe Complex Sign Identity and Mod-p Four-Linear-Form Survival Count`).
Live URL: `https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-ms05-centered-dilation-sign-and-four-form-survival`
Upstream community module: `Conjectures.Goldbach.Ms05CenteredDilationSignAndFourFormSurvival`. -/
def Task02Stmt : Prop :=
  letI := Classical.propDecidable;
  (∀ (k : ℕ) (N_p : Fin k → ℝ) (hit : Fin k → Bool),
    (∀ i : Fin k, 0 < N_p i) →
    (Finset.univ : Finset (Fin k)).prod
        (fun i => (if hit i then (1 : ℝ) else 0) - 1 / N_p i) =
      ((Finset.univ : Finset (Fin k)).powerset).sum (fun I =>
        ((-1 : ℝ) ^ I.card) * (1 / (I.prod N_p)) *
          (((Finset.univ : Finset (Fin k)) \ I).prod
            (fun i => if hit i then (1 : ℝ) else 0)))) ∧
  (let sgn_c : ℂ → ℂ := fun w => if w = 0 then 0 else w / (‖w‖ : ℂ)
   ∀ u v : ℂ, star (sgn_c (u * v)) * u = (‖u‖ : ℂ) * star (sgn_c v)) ∧
  (∀ (p : ℕ) [NeZero p],
    p.Prime →
    (((Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).filter
      (fun xyz =>
        xyz.1 ≠ 0 ∧ xyz.2.1 ≠ 0 ∧ xyz.2.2 ≠ 0 ∧ xyz.1 + xyz.2.1 - xyz.2.2 ≠ 0)).card =
      (p - 1) * (p ^ 2 - 3 * p + 3)))

/-- Named alias for `Task02Stmt` (`L-goldbach-ms05-centered-dilation-sign-and-four-form-survival`). -/
abbrev CommunityCenteredDilationSignAndFourFormSurvivalStmt : Prop := Task02Stmt

/-- Exact statement of `L-goldbach-ms05-walsh-low-degree-truncation-rwise-independence` (`Boolean Hypercube Low-Degree Walsh Truncation and Total-Variation Coupling to Exact r-Wise Independence`).
Live URL: `https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-ms05-walsh-low-degree-truncation-rwise-independence`
Upstream community module: `Conjectures.Goldbach.Ms05WalshLowDegreeTruncationRwiseIndependence`. -/
def Task03Stmt : Prop :=
  letI := Classical.propDecidable;
  ∀ (m r : ℕ) (f : (Fin m → Bool) → ℝ),
    1 ≤ m → 1 ≤ r → r ≤ m →
    (∀ x : Fin m → Bool, 0 ≤ f x) →
    ((2 : ℝ) ^ (- (m : ℤ))) * ((Finset.univ : Finset (Fin m → Bool)).sum f) = 1 →
    let W_char : Finset (Fin m) → (Fin m → Bool) → ℝ := fun S x =>
      S.prod (fun i => if x i then (-1 : ℝ) else 1)
    let f_hat : Finset (Fin m) → ℝ := fun S =>
      ((2 : ℝ) ^ (- (m : ℤ))) *
        ((Finset.univ : Finset (Fin m → Bool)).sum (fun x => f x * W_char S x))
    let lowS : Finset (Finset (Fin m)) :=
      (Finset.univ : Finset (Finset (Fin m))).filter (fun S => 1 ≤ S.card ∧ S.card ≤ r)
    let H_r : (Fin m → Bool) → ℝ := fun x =>
      lowS.sum (fun S => f_hat S * W_char S x)
    let h0 : ℝ := lowS.sum (fun S => |f_hat S|)
    let f_ind : (Fin m → Bool) → ℝ := fun x => (f x - H_r x + h0) / (1 + h0)
    (∀ x : Fin m → Bool, 0 ≤ f_ind x) ∧
    (((2 : ℝ) ^ (- (m : ℤ))) * ((Finset.univ : Finset (Fin m → Bool)).sum f_ind) = 1) ∧
    (((2 : ℝ) ^ (- (m : ℤ))) *
      ((Finset.univ : Finset (Fin m → Bool)).sum (fun x => |f x - f_ind x|)) ≤ 2 * h0) ∧
    (∀ (J : Finset (Fin m)) (pat : Fin m → Bool),
      J.card ≤ r →
      ((2 : ℝ) ^ (- (m : ℤ))) *
        (((Finset.univ : Finset (Fin m → Bool)).filter
          (fun x => ∀ i ∈ J, x i = pat i)).sum f_ind) =
        (2 : ℝ) ^ (- (J.card : ℤ)))

/-- Named alias for `Task03Stmt` (`L-goldbach-ms05-walsh-low-degree-truncation-rwise-independence`). -/
abbrev CommunityWalshLowDegreeTruncationRwiseIndependenceStmt : Prop := Task03Stmt

/-- Exact statement of `L-goldbach-ms05-high-rank-minor-cauchy-schwarz-elimination` (`Invertible Square Minor Cauchy–Schwarz Decoupling and Product-Measure Divisibility Decay Bound`).
Live URL: `https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-ms05-high-rank-minor-cauchy-schwarz-elimination`
Upstream community module: `Conjectures.Goldbach.Ms05HighRankMinorCauchySchwarzElimination`. -/
def Task04Stmt : Prop :=
  letI := Classical.propDecidable;
  ∀ (r0 Mc My dM : ℕ)
    (B1 : Matrix (Fin r0) (Fin r0) ℂ)
    (mu_c : Fin r0 → Fin Mc → ℝ) (mu_y : Fin r0 → Fin My → ℝ)
    (val_y : Fin My → ℂ) (f_off : (Fin r0 → Fin Mc) → Fin r0 → ℂ)
    (dvd_rel : Fin Mc → ℂ → Prop) (alpha : ℝ),
    1 ≤ r0 → 0 < alpha → B1.det ≠ 0 → Function.Injective val_y →
    (∀ i : Fin r0, (∀ a : Fin Mc, 0 ≤ mu_c i a ∧ mu_c i a ≤ alpha) ∧
      (Finset.univ : Finset (Fin Mc)).sum (mu_c i) = 1) →
    (∀ i : Fin r0, (∀ b : Fin My, 0 ≤ mu_y i b ∧ mu_y i b ≤ alpha) ∧
      (Finset.univ : Finset (Fin My)).sum (mu_y i) = 1) →
    (∀ a : Fin Mc, dvd_rel a 0) →
    (∀ (a : Fin Mc) (u v : ℂ), dvd_rel a u → dvd_rel a v → dvd_rel a (u - v)) →
    (∀ (y y' : Fin r0 → Fin My) (i : Fin r0),
      let diff_i : ℂ := (B1.mulVec (fun j => val_y (y j) - val_y (y' j))) i
      diff_i ≠ 0 →
      (((Finset.univ : Finset (Fin Mc)).filter (fun a => dvd_rel a diff_i)).card ≤ dM)) →
    let p0 : ℝ :=
      (Finset.univ : Finset (Fin r0 → Fin Mc)).sum (fun c =>
        ((Finset.univ : Finset (Fin r0)).prod (fun i => mu_c i (c i))) *
          ((Finset.univ : Finset (Fin r0 → Fin My)).sum (fun y =>
            if ∀ i : Fin r0, dvd_rel (c i) ((B1.mulVec (fun j => val_y (y j))) i + f_off c i) then
              (Finset.univ : Finset (Fin r0)).prod (fun i => mu_y i (y i))
            else 0)))
    p0 ^ 2 ≤ (alpha * (1 + (dM : ℝ))) ^ r0

/-- Named alias for `Task04Stmt` (`L-goldbach-ms05-high-rank-minor-cauchy-schwarz-elimination`). -/
abbrev CommunityHighRankMinorCauchySchwarzEliminationStmt : Prop := Task04Stmt

/-- Exact statement of `L-goldbach-ms05-minimal-witness-subcover-private-singletons` (`Inclusion-Minimal Witness Subcover Private-Element Extraction and Linear Cardinality Bound`).
Live URL: `https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-ms05-minimal-witness-subcover-private-singletons`
Upstream community module: `Conjectures.Goldbach.Ms05MinimalWitnessSubcoverPrivateSingletons`. -/
def Task05Stmt : Prop :=
  letI := Classical.propDecidable;
  ∀ (N_univ M_cap : ℕ) (U : Finset (Fin N_univ)) (F : Finset (Finset (Fin N_univ))),
    1 ≤ M_cap →
    U ⊆ F.biUnion (fun W => W) →
    (∀ W ∈ F, (W ∩ U).card ≤ M_cap) →
    ∃ F' : Finset (Finset (Fin N_univ)),
      F' ⊆ F ∧
      U ⊆ F'.biUnion (fun W => W) ∧
      (∀ W ∈ F', ∃ x ∈ U, x ∈ W ∧ ∀ W' ∈ F', W' ≠ W → x ∉ W') ∧
      U.card ≤ M_cap * F'.card

/-- Named alias for `Task05Stmt` (`L-goldbach-ms05-minimal-witness-subcover-private-singletons`). -/
abbrev CommunityMinimalWitnessSubcoverPrivateSingletonsStmt : Prop := Task05Stmt

/-- Exact statement of `L-goldbach-ms05-independent-line-turn-forest-and-suffix-bound` (`Linearly Independent Affine Line-Turn Cycle Impossibility (Forest Property) and Backward Suffix Weight Bound`).
Live URL: `https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-ms05-independent-line-turn-forest-and-suffix-bound`
Upstream community module: `Conjectures.Goldbach.Ms05IndependentLineTurnForestAndSuffixBound`. -/
def Task06Stmt : Prop :=
  letI := Classical.propDecidable;
  (∀ (d m r : ℕ) (p_base dir : Fin m → Fin d → ℂ)
     (L_idx : Fin r → Fin m) (P_pt : Fin r → Fin d → ℂ)
     (hr : 0 < r),
    2 ≤ r →
    LinearIndependent ℂ dir →
    Function.Injective L_idx →
    (∀ s : Fin r,
      let s_prev : Fin r := ⟨(s.val + r - 1) % r, Nat.mod_lt _ hr⟩
      P_pt s ≠ P_pt s_prev ∧
      (∃ t1 : ℂ, P_pt s_prev = p_base (L_idx s) + t1 • dir (L_idx s)) ∧
      (∃ t2 : ℂ, P_pt s = p_base (L_idx s) + t2 • dir (L_idx s))) →
    False) ∧
  (∀ (Q_card m n0 : ℕ) (step : ℕ → Fin Q_card → ℕ)
     (W : ℕ → Fin Q_card → ℝ) (K : ℝ),
    0 ≤ K →
    (∀ (n : ℕ) (q : Fin Q_card), 0 ≤ W n q) →
    (∀ n : ℕ, (Finset.univ : Finset (Fin Q_card)).sum (fun q => W n q) ≤ K) →
    ((Finset.univ : Finset (Fin m → Fin Q_card)).sum (fun w =>
      let st : ℕ → ℕ := fun t =>
        ((List.finRange m).take t).foldl (fun s idx => step s (w idx)) n0
      (Finset.univ : Finset (Fin m)).prod (fun t => W (st t.val) (w t)))) ≤ K ^ m)

/-- Named alias for `Task06Stmt` (`L-goldbach-ms05-independent-line-turn-forest-and-suffix-bound`). -/
abbrev CommunityIndependentLineTurnForestAndSuffixBoundStmt : Prop := Task06Stmt

/-- Exact statement of `L-goldbach-ms05-nonbacktracking-resolvent-spectral-transfer` (`Ihara–Bass Nonbacktracking Resolvent Identity and Hermitian Sum Spectral Transfer <= 3m`).
Live URL: `https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-ms05-nonbacktracking-resolvent-spectral-transfer`
Upstream community module: `Conjectures.Goldbach.Ms05NonbacktrackingResolventSpectralTransfer`. -/
def Task07Stmt : Prop :=
  letI := Classical.propDecidable;
  ∀ (D N : ℕ) (A : Fin D → Matrix (Fin N) (Fin N) ℂ)
    (E : Matrix (Fin N) (Fin N) ℂ) (m : ℝ),
    1 ≤ D → 1 ≤ N → 0 < m →
    (∀ d : Fin D, (A d).IsHermitian) →
    E.IsHermitian → E * E = E →
    let norm2 : (Fin N → ℂ) → ℝ := fun x =>
      (Finset.univ : Finset (Fin N)).sum (fun i => ‖x i‖ ^ 2)
    let cH : Matrix (Fin D × Fin N) (Fin D × Fin N) ℂ := fun a b =>
      if a.1 ≠ b.1 then A b.1 a.2 b.2 else 0
    (∀ (d : Fin D) (x : Fin N → ℂ), norm2 ((A d).mulVec x) ≤ (m ^ 2) * norm2 x) →
    (∀ x : Fin N → ℂ, E.mulVec x = x →
      (Finset.univ : Finset (Fin D)).sum (fun d => norm2 ((A d).mulVec x)) ≤ (m ^ 2) * norm2 x) →
    (∀ (u : ℝ) (z : (Fin D × Fin N) → ℂ),
      |u| ≤ 1 / (2 * m) → ((u : ℂ) • (cH.mulVec z)) = z → z = 0) →
    ∀ v : Fin N → ℂ,
      let w : Fin N → ℂ := E.mulVec v
      let S_mat : Matrix (Fin N) (Fin N) ℂ := (Finset.univ : Finset (Fin D)).sum A
      |(Finset.univ : Finset (Fin N)).sum (fun i => (star (w i) * (S_mat.mulVec w) i).re)| ≤
        3 * m * norm2 v

/-- Named alias for `Task07Stmt` (`L-goldbach-ms05-nonbacktracking-resolvent-spectral-transfer`). -/
abbrev CommunityNonbacktrackingResolventSpectralTransferStmt : Prop := Task07Stmt

/-- Exact statement of `L-goldbach-ms05-divisor-odd-part-split-and-ctau-bounds` (`Divisor-Factor Dyadic-Odd Split Bijection and Gaussian Shifted Divisor Collision Constant Bounds`).
Live URL: `https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-ms05-divisor-odd-part-split-and-ctau-bounds`
Upstream community module: `Conjectures.Goldbach.Ms05DivisorOddPartSplitAndCtauBounds`. -/
def Task08Stmt : Prop :=
  letI := Classical.propDecidable;
  let b_exp : ℕ → ℕ := fun h => (h + 1).factorization 2
  let o_part : ℕ → ℕ := fun h => (h + 1) / (2 ^ ((h + 1).factorization 2))
  (∀ h : ℕ, Odd (o_part h) ∧ (2 ^ (b_exp h)) * o_part h = h + 1) ∧
  (∀ (r : ℕ) (v w : Fin r → ℕ),
    ((Finset.univ : Finset (Fin r)).prod (fun i => v i + 1) =
     (Finset.univ : Finset (Fin r)).prod (fun i => w i + 1)) ↔
    ((Finset.univ : Finset (Fin r)).sum (fun i => b_exp (v i)) =
     (Finset.univ : Finset (Fin r)).sum (fun i => b_exp (w i)) ∧
     (Finset.univ : Finset (Fin r)).prod (fun i => o_part (v i)) =
     (Finset.univ : Finset (Fin r)).prod (fun i => o_part (w i)))) ∧
  (∀ (M H : ℕ) (P : Fin M → ℕ) (hM : 0 < M),
    2 ≤ H → P ⟨0, hM⟩ = 2 →
    (∀ i : Fin M, 1 ≤ i.val → 5 ≤ P i) →
    let q_loc : ℕ → (Fin (H + 1) × Fin (H + 1)) → ℝ := fun Pv jk =>
      if jk.1.val = 0 ∧ jk.2.val = 0 then 1 - 2 / (Pv : ℝ)
      else if jk.2.val = 0 ∧ jk.1.val < H then
        (1 - 1 / (Pv : ℝ)) * ((Pv : ℝ) ^ (- (jk.1.val : ℤ)))
      else if jk.1.val = 0 ∧ jk.2.val < H then
        (1 - 1 / (Pv : ℝ)) * ((Pv : ℝ) ^ (- (jk.2.val : ℤ)))
      else if (jk.1.val = H ∧ jk.2.val = 0) ∨ (jk.1.val = 0 ∧ jk.2.val = H) then
        (Pv : ℝ) ^ (- (H : ℤ))
      else 0
    let c_M : ℝ :=
      ((Finset.univ : Finset (Fin M → Fin (H + 1) × Fin (H + 1))).filter (fun v =>
        (Finset.univ : Finset (Fin M)).prod (fun i => o_part (v i).1.val) =
        (Finset.univ : Finset (Fin M)).prod (fun i => o_part (v i).2.val))).sum
        (fun v => (Finset.univ : Finset (Fin M)).prod (fun i => q_loc (P i) (v i)))
    (Finset.univ : Finset (Fin M)).prod (fun i => 1 - 2 / ((P i : ℝ) ^ 2)) ≤ c_M ∧
    c_M ≤ 1 - (1 / 8 : ℝ) *
      (((Finset.univ : Finset (Fin M)).filter (fun i => 1 ≤ i.val)).prod
        (fun i => 1 - 2 / ((P i : ℝ) ^ 2))))

/-- Named alias for `Task08Stmt` (`L-goldbach-ms05-divisor-odd-part-split-and-ctau-bounds`). -/
abbrev CommunityDivisorOddPartSplitAndCtauBoundsStmt : Prop := Task08Stmt

end
end GaussianTwoPointElliott.Community
