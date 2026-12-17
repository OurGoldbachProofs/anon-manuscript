import MortonSilverman1D.Community.GlueAssembly
import MortonSilverman1D.Community.Harvested.Ms19SegreHeightRamificationAndVojtaProductReduction
import MortonSilverman1D.Community.Harvested.Ms19SylvesterResultantBezoutAndCanonicalHeight
import MortonSilverman1D.Community.Harvested.Ms19MahlerVandermondeDiscriminantAndNorthcottCount
import MortonSilverman1D.Community.Harvested.Ms19BakerHomogeneousIterateBasisAndCollisionDet
import MortonSilverman1D.Community.Harvested.Ms19RationalFrameMinorInterpolationHeight
import MortonSilverman1D.Community.Harvested.Ms19QuadraticHalfHeightHornerLatticeAndDynatomic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Discharged `CommunityHarvestBundle` and closed-loop assembly wrappers for
`MortonSilverman1D`.

Instantiates `CommunityHarvestBundle` directly from the 6 community-proved theorems
stored verbatim in `MortonSilverman1D.Community.Harvested.*`, eliminating the abstract
`CommunityHarvestBundle` parameter from the downstream assembly theorems.
-/

namespace MortonSilverman1D.Community

noncomputable section

/-- Discharged bundle combining all 6 community-proved `L-erdos-ms19-*` theorems. -/
theorem harvestedCommunityBundle : CommunityHarvestBundle :=
  CommunityHarvestBundle.ofTasks
    Conjectures.Erdos.Ms19SegreHeightRamificationAndVojtaProductReduction
    Conjectures.Erdos.Ms19SylvesterResultantBezoutAndCanonicalHeight
    Conjectures.Erdos.Ms19MahlerVandermondeDiscriminantAndNorthcottCount
    Conjectures.Erdos.Ms19BakerHomogeneousIterateBasisAndCollisionDet
    Conjectures.Erdos.Ms19RationalFrameMinorInterpolationHeight
    Conjectures.Erdos.Ms19QuadraticHalfHeightHornerLatticeAndDynatomic

/-- Closed-loop Theorem 1 (full 1D Morton–Silverman preperiodic bound and field-uniform
dynamical Lang height gap) using `harvestedCommunityBundle`. -/
theorem harvested_full_morton_silverman_and_dynamical_lang
    {ι α K : Type} [Field K] [CharZero K] (F : LineFamily ι α K) (L : F.Laws)
    (truncated : ∀ m D : ℕ, 1 ≤ m → 1 ≤ D → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, ∃ Z : Set (MvPolynomial (Fin m) ℚ), (∃ G ∈ Z, G ≠ 0) ∧
        ∀ s : Sample ι α m, F.degree s.idx ≤ D →
          (∃ G ∈ Z, MvPolynomial.aeval (fun j => F.coord s.idx (anchors s.anchor) (s.x j)) G ≠ 0) →
          (Finset.univ.sum (fun j : Fin m => F.frame s.idx (anchors s.anchor) (s.x j))) ≤
            F.disc s.idx s.T + F.unionCount m s +
              ε * (Finset.univ.sum (fun j : Fin m => F.frame s.idx (anchors s.anchor) (s.x j))) + C)
    (model : ∀ i : ι, 2 ≤ F.deg i →
      let d : ℕ := F.deg i
      let R : ℝ := 2 * (d : ℝ) + Real.log (Nat.factorial (2 * d) : ℝ)
      1 ≤ F.H i ∧
      (∀ x : α, |F.h i (F.f i x) - (d : ℝ) * F.h i x| ≤ R * F.H i) ∧
      (∀ x : α, Filter.Tendsto (fun n : ℕ => F.h i (((F.f i)^[n]) x) / ((d : ℝ) ^ n))
        Filter.atTop (nhds (F.hat i x))) ∧
      (∀ T : Finset α, F.bad i T ≤ 2 * (d : ℝ) * (F.H i - 1) + Real.log (Nat.factorial (2 * d) : ℝ)))
    (primitive : ∀ D : ℕ, 1 ≤ D → ∀ b : ℝ, 1 ≤ b → ∀ i : ι, F.degree i ≤ D →
      ∀ T : Finset α, (∀ x ∈ T, F.h i x ≤ b * F.H i) → ∃ t : ℝ, 0 ≤ t ∧
        t ≤ (D : ℝ) * (b * F.H i + 2 * Real.log ((D : ℝ) + 1)) + Real.log ((D : ℝ) + 1) ∧
        F.disc i T ≤ ((D : ℝ) - 1) * (Real.log 2 + 2 * ((D : ℝ) + 1) * t))
    (encode : ∀ (D : ℕ) (L₀ : ℝ) (U : ℕ), 1 ≤ D → 0 ≤ L₀ →
      ((2 : ℝ) ^ D) * Real.exp ((D : ℝ) * L₀) < (U : ℝ) → ∀ i : ι, F.degree i ≤ D →
      ∀ S : Finset α, (∀ x ∈ S, F.h i x ≤ L₀) →
        Nonempty (S ↪ Option ((Fin (D + 1) → Fin (2 * U + 1)) × Fin D)))
    (row : ι → Finset α → α → ℕ → ℝ)
    (comparison : ∀ i T, 2 ≤ F.deg i → ∀ x ∈ T, ∀ r : ℕ,
      row i T x r ≤ ((F.deg i : ℝ) ^ r) * F.hat i x + LineFamily.resultantA (F.deg i) * F.H i)
    (localData : ∀ i T, 2 ≤ F.deg i → ∀ k : ℕ, 1 ≤ k → ∀ Q : Finset α, Q ⊆ T → Q.card = F.deg i ^ k →
      (∀ w : ℕ, 0 ≤ F.defect i T k Q w ∧ (w ∉ F.badPlaces i T → F.basisVal i T k w = 0)) ∧
      ∃ (W : Finset ℕ) (wt : ℕ → ℝ) (arch : ℝ),
        (∀ w : ℕ, 0 ≤ wt w) ∧
        - Real.log (Nat.factorial (F.deg i ^ k) : ℝ) ≤ arch ∧
        Q.sum (fun x => Q.sum (fun y => F.e i T x y)) =
          2 * (W.filter (fun w => w ∉ F.badPlaces i T)).sum (fun w => wt w * F.defect i T k Q w) ∧
        W.sum (fun w => wt w * F.defect i T k Q w) + arch =
          ((F.deg i : ℝ) - 1) * Q.sum (fun x => (Finset.range k).sum (fun r => row i T x r)))
    (minors : ∀ i (a : Fin 3 ↪ α), 2 ≤ F.deg i → ∀ S : Finset α, S.card = 2 * F.deg i + 1 →
      ∃ (W : Finset ℕ) (coeff loss : ℕ → ℝ) (mrow : ℕ → α → ℝ),
        F.H i - 1 ≤ W.sum coeff ∧
        W.sum loss ≤ 1 ∧
        (∀ w ∈ W, coeff w ≤ S.sum (fun x => mrow w x) +
          loss w * Real.log (Nat.factorial (2 * F.deg i + 1) : ℝ)) ∧
        (∀ x ∈ S, W.sum (fun w => mrow w x) =
          (F.deg i : ℝ) * F.frame i a x + F.frame i a (F.f i x))) :
    (∃ B_preper, LineBound F B_preper) ∧
    (∀ d D : ℕ, 2 ≤ d → 1 ≤ D →
      ∃ (a : ℝ) (B_gap : ℕ), 0 < a ∧ 1 ≤ B_gap ∧ F.Small d D a B_gap ∧
        ∀ i, F.deg i = d → F.degree i ≤ D → ∀ x,
          Function.Injective (fun j : ℕ => (F.f i)^[j] x) →
            a / (d : ℝ) ^ B_gap * F.H i < F.hat i x) :=
  harvest_full_morton_silverman_and_dynamical_lang harvestedCommunityBundle F L truncated
    model primitive encode row comparison localData minors

/-- Closed-loop Theorem 11 (quadratic bounded-degree dynatomic finiteness)
using `harvestedCommunityBundle`. -/
theorem harvested_quadratic_period_finiteness
    {ι α K : Type} [Field K] [CharZero K] (F : LineFamily ι α K) (L : F.Laws)
    (truncated : ∀ m D : ℕ, 1 ≤ m → 1 ≤ D → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, ∃ Z : Set (MvPolynomial (Fin m) ℚ), (∃ G ∈ Z, G ≠ 0) ∧
        ∀ s : Sample ι α m, F.degree s.idx ≤ D →
          (∃ G ∈ Z, MvPolynomial.aeval (fun j => F.coord s.idx (anchors s.anchor) (s.x j)) G ≠ 0) →
          (Finset.univ.sum (fun j : Fin m => F.frame s.idx (anchors s.anchor) (s.x j))) ≤
            F.disc s.idx s.T + F.unionCount m s +
              ε * (Finset.univ.sum (fun j : Fin m => F.frame s.idx (anchors s.anchor) (s.x j))) + C)
    (model : ∀ i : ι, 2 ≤ F.deg i →
      let d : ℕ := F.deg i
      let R : ℝ := 2 * (d : ℝ) + Real.log (Nat.factorial (2 * d) : ℝ)
      1 ≤ F.H i ∧
      (∀ x : α, |F.h i (F.f i x) - (d : ℝ) * F.h i x| ≤ R * F.H i) ∧
      (∀ x : α, Filter.Tendsto (fun n : ℕ => F.h i (((F.f i)^[n]) x) / ((d : ℝ) ^ n))
        Filter.atTop (nhds (F.hat i x))) ∧
      (∀ T : Finset α, F.bad i T ≤ 2 * (d : ℝ) * (F.H i - 1) + Real.log (Nat.factorial (2 * d) : ℝ)))
    (primitive : ∀ D : ℕ, 1 ≤ D → ∀ b : ℝ, 1 ≤ b → ∀ i : ι, F.degree i ≤ D →
      ∀ T : Finset α, (∀ x ∈ T, F.h i x ≤ b * F.H i) → ∃ t : ℝ, 0 ≤ t ∧
        t ≤ (D : ℝ) * (b * F.H i + 2 * Real.log ((D : ℝ) + 1)) + Real.log ((D : ℝ) + 1) ∧
        F.disc i T ≤ ((D : ℝ) - 1) * (Real.log 2 + 2 * ((D : ℝ) + 1) * t))
    (encode : ∀ (D : ℕ) (L₀ : ℝ) (U : ℕ), 1 ≤ D → 0 ≤ L₀ →
      ((2 : ℝ) ^ D) * Real.exp ((D : ℝ) * L₀) < (U : ℝ) → ∀ i : ι, F.degree i ≤ D →
      ∀ S : Finset α, (∀ x ∈ S, F.h i x ≤ L₀) →
        Nonempty (S ↪ Option ((Fin (D + 1) → Fin (2 * U + 1)) × Fin D)))
    (row : ι → Finset α → α → ℕ → ℝ)
    (comparison : ∀ i T, 2 ≤ F.deg i → ∀ x ∈ T, ∀ r : ℕ,
      row i T x r ≤ ((F.deg i : ℝ) ^ r) * F.hat i x + LineFamily.resultantA (F.deg i) * F.H i)
    (localData : ∀ i T, 2 ≤ F.deg i → ∀ k : ℕ, 1 ≤ k → ∀ Q : Finset α, Q ⊆ T → Q.card = F.deg i ^ k →
      (∀ w : ℕ, 0 ≤ F.defect i T k Q w ∧ (w ∉ F.badPlaces i T → F.basisVal i T k w = 0)) ∧
      ∃ (W : Finset ℕ) (wt : ℕ → ℝ) (arch : ℝ),
        (∀ w : ℕ, 0 ≤ wt w) ∧
        - Real.log (Nat.factorial (F.deg i ^ k) : ℝ) ≤ arch ∧
        Q.sum (fun x => Q.sum (fun y => F.e i T x y)) =
          2 * (W.filter (fun w => w ∉ F.badPlaces i T)).sum (fun w => wt w * F.defect i T k Q w) ∧
        W.sum (fun w => wt w * F.defect i T k Q w) + arch =
          ((F.deg i : ℝ) - 1) * Q.sum (fun x => (Finset.range k).sum (fun r => row i T x r)))
    (minors : ∀ i (a : Fin 3 ↪ α), 2 ≤ F.deg i → ∀ S : Finset α, S.card = 2 * F.deg i + 1 →
      ∃ (W : Finset ℕ) (coeff loss : ℕ → ℝ) (mrow : ℕ → α → ℝ),
        F.H i - 1 ≤ W.sum coeff ∧
        W.sum loss ≤ 1 ∧
        (∀ w ∈ W, coeff w ≤ S.sum (fun x => mrow w x) +
          loss w * Real.log (Nat.factorial (2 * F.deg i + 1) : ℝ)) ∧
        (∀ x ∈ S, W.sum (fun w => mrow w x) =
          (F.deg i : ℝ) * F.frame i a x + F.frame i a (F.f i x)))
    {β : Type} {D : ℕ} (hD : 1 ≤ D)
    (portrait : ℕ → ℕ → Set β) (disc hc : β → ℝ) (slope : ℕ → ℕ → ℝ)
    (half : ∃ L₀ : ℝ, 0 ≤ L₀ ∧ ∀ m n : ℕ, 1 ≤ n → ∀ x ∈ portrait m n, ∃ t : ℝ,
      t ≤ hc x / 2 + L₀ ∧ disc x ≤ ((D : ℝ) - 1) * (2 * t + Real.log 2))
    (ram : ∀ n : ℕ, 1 ≤ n → slope 0 n = bmSigma n ∧ slope 1 n = bmSigma n ∧
      ∀ m : ℕ, 1 ≤ m → slope m n + 1 / 2 ≤ slope (m + 1) n)
    (curve : ∀ m n : ℕ, 1 ≤ n → ∀ s : ℝ, 0 < s → s < slope m n →
      ∃ (C : ℝ) (E : Set β), E.Finite ∧ ∀ x ∈ portrait m n, x ∉ E →
        s * hc x ≤ disc x + C)
    (north : ∀ m n : ℕ, 1 ≤ n → ∀ L₀ : ℝ, {x ∈ portrait m n | hc x ≤ L₀}.Finite)
    (realize : ∀ m n, 1 ≤ n → ∀ y ∈ portrait m n, ∃ (i : ι) (S : Finset α),
      F.deg i = 2 ∧ F.degree i ≤ D ∧ S.card = m + n ∧
      ∀ x ∈ S, ¬ Function.Injective fun j : ℕ => (F.f i)^[j] x) :
    {x | ∃ m n, 1 ≤ n ∧ QuadraticRange D m n ∧ x ∈ portrait m n}.Finite :=
  harvest_quadratic_period_finiteness harvestedCommunityBundle F L truncated model primitive
    encode row comparison localData minors hD portrait disc hc slope half ram curve north realize

/-- Closed-loop Theorem 8 (projection-flag tower uniform preperiodic bound)
using `harvestedCommunityBundle`. -/
theorem harvested_flag_tower_preper
    {ι α K β : Type} [Field K] [CharZero K] [DecidableEq β]
    {d D : ℕ} (F : LineFamily ι α K) (L : F.Laws)
    (truncated : ∀ m D₀ : ℕ, 1 ≤ m → 1 ≤ D₀ → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, ∃ Z : Set (MvPolynomial (Fin m) ℚ), (∃ G ∈ Z, G ≠ 0) ∧
        ∀ s : Sample ι α m, F.degree s.idx ≤ D₀ →
          (∃ G ∈ Z, MvPolynomial.aeval (fun j => F.coord s.idx (anchors s.anchor) (s.x j)) G ≠ 0) →
          (Finset.univ.sum (fun j : Fin m => F.frame s.idx (anchors s.anchor) (s.x j))) ≤
            F.disc s.idx s.T + F.unionCount m s +
              ε * (Finset.univ.sum (fun j : Fin m => F.frame s.idx (anchors s.anchor) (s.x j))) + C)
    (model : ∀ i : ι, 2 ≤ F.deg i →
      let d₀ : ℕ := F.deg i
      let R : ℝ := 2 * (d₀ : ℝ) + Real.log (Nat.factorial (2 * d₀) : ℝ)
      1 ≤ F.H i ∧
      (∀ x : α, |F.h i (F.f i x) - (d₀ : ℝ) * F.h i x| ≤ R * F.H i) ∧
      (∀ x : α, Filter.Tendsto (fun n : ℕ => F.h i (((F.f i)^[n]) x) / ((d₀ : ℝ) ^ n))
        Filter.atTop (nhds (F.hat i x))) ∧
      (∀ T : Finset α, F.bad i T ≤ 2 * (d₀ : ℝ) * (F.H i - 1) + Real.log (Nat.factorial (2 * d₀) : ℝ)))
    (primitive : ∀ D₀ : ℕ, 1 ≤ D₀ → ∀ b : ℝ, 1 ≤ b → ∀ i : ι, F.degree i ≤ D₀ →
      ∀ T : Finset α, (∀ x ∈ T, F.h i x ≤ b * F.H i) → ∃ t : ℝ, 0 ≤ t ∧
        t ≤ (D₀ : ℝ) * (b * F.H i + 2 * Real.log ((D₀ : ℝ) + 1)) + Real.log ((D₀ : ℝ) + 1) ∧
        F.disc i T ≤ ((D₀ : ℝ) - 1) * (Real.log 2 + 2 * ((D₀ : ℝ) + 1) * t))
    (encode : ∀ (D₀ : ℕ) (L₀ : ℝ) (U : ℕ), 1 ≤ D₀ → 0 ≤ L₀ →
      ((2 : ℝ) ^ D₀) * Real.exp ((D₀ : ℝ) * L₀) < (U : ℝ) → ∀ i : ι, F.degree i ≤ D₀ →
      ∀ S : Finset α, (∀ x ∈ S, F.h i x ≤ L₀) →
        Nonempty (S ↪ Option ((Fin (D₀ + 1) → Fin (2 * U + 1)) × Fin D₀)))
    (row : ι → Finset α → α → ℕ → ℝ)
    (comparison : ∀ i T, 2 ≤ F.deg i → ∀ x ∈ T, ∀ r : ℕ,
      row i T x r ≤ ((F.deg i : ℝ) ^ r) * F.hat i x + LineFamily.resultantA (F.deg i) * F.H i)
    (localData : ∀ i T, 2 ≤ F.deg i → ∀ k : ℕ, 1 ≤ k → ∀ Q : Finset α, Q ⊆ T → Q.card = F.deg i ^ k →
      (∀ w : ℕ, 0 ≤ F.defect i T k Q w ∧ (w ∉ F.badPlaces i T → F.basisVal i T k w = 0)) ∧
      ∃ (W : Finset ℕ) (wt : ℕ → ℝ) (arch : ℝ),
        (∀ w : ℕ, 0 ≤ wt w) ∧
        - Real.log (Nat.factorial (F.deg i ^ k) : ℝ) ≤ arch ∧
        Q.sum (fun x => Q.sum (fun y => F.e i T x y)) =
          2 * (W.filter (fun w => w ∉ F.badPlaces i T)).sum (fun w => wt w * F.defect i T k Q w) ∧
        W.sum (fun w => wt w * F.defect i T k Q w) + arch =
          ((F.deg i : ℝ) - 1) * Q.sum (fun x => (Finset.range k).sum (fun r => row i T x r)))
    (minors : ∀ i (a : Fin 3 ↪ α), 2 ≤ F.deg i → ∀ S : Finset α, S.card = 2 * F.deg i + 1 →
      ∃ (W : Finset ℕ) (coeff loss : ℕ → ℝ) (mrow : ℕ → α → ℝ),
        F.H i - 1 ≤ W.sum coeff ∧
        W.sum loss ≤ 1 ∧
        (∀ w ∈ W, coeff w ≤ S.sum (fun x => mrow w x) +
          loss w * Real.log (Nat.factorial (2 * F.deg i + 1) : ℝ)) ∧
        (∀ x ∈ S, W.sum (fun w => mrow w x) =
          (F.deg i : ℝ) * F.frame i a x + F.frame i a (F.f i x)))
    (hd : 2 ≤ d) (hD : 1 ≤ D) :
    ∃ B_bound, LineBound F B_bound ∧ ∀ (N : ℕ) (T : ℕ → Finset β), OnLine F d D (T 0 : Set β) →
      (∀ k < N, ∃ (c : β) (π : β → β),
        (∀ x ∈ (T (k + 1)).erase c, π x ∈ T k) ∧
        ∀ y ∈ T k, ∃ (i j : ℕ) (t : β → β) (U : Finset β),
          i ≤ (T k).card ∧ 1 ≤ j ∧ j ≤ (T k).card ∧ OnLine F (d ^ j) D (U : Set β) ∧
          let W := ((T (k + 1)).erase c).filter fun x => π x = y
          (∀ x ∈ W, t x ∈ U) ∧ ∀ z ∈ U, (W.filter fun x => t x = z).card ≤ d ^ i) →
      (T N).card ≤ towerBound B_bound d D N :=
  harvest_flag_tower_preper harvestedCommunityBundle F L truncated model primitive
    encode row comparison localData minors hd hD

/-- Closed-loop Corollary 9 (finite-factor uniform preperiodic bound)
using `harvestedCommunityBundle`. -/
theorem harvested_finite_factor_preper
    {ι α K β γ : Type} [Field K] [CharZero K] [DecidableEq β]
    {D s a b : ℕ} (F : LineFamily ι α K) (L : F.Laws)
    (truncated : ∀ m D₀ : ℕ, 1 ≤ m → 1 ≤ D₀ → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, ∃ Z : Set (MvPolynomial (Fin m) ℚ), (∃ G ∈ Z, G ≠ 0) ∧
        ∀ s₀ : Sample ι α m, F.degree s₀.idx ≤ D₀ →
          (∃ G ∈ Z, MvPolynomial.aeval (fun j => F.coord s₀.idx (anchors s₀.anchor) (s₀.x j)) G ≠ 0) →
          (Finset.univ.sum (fun j : Fin m => F.frame s₀.idx (anchors s₀.anchor) (s₀.x j))) ≤
            F.disc s₀.idx s₀.T + F.unionCount m s₀ +
              ε * (Finset.univ.sum (fun j : Fin m => F.frame s₀.idx (anchors s₀.anchor) (s₀.x j))) + C)
    (model : ∀ i : ι, 2 ≤ F.deg i →
      let d₀ : ℕ := F.deg i
      let R : ℝ := 2 * (d₀ : ℝ) + Real.log (Nat.factorial (2 * d₀) : ℝ)
      1 ≤ F.H i ∧
      (∀ x : α, |F.h i (F.f i x) - (d₀ : ℝ) * F.h i x| ≤ R * F.H i) ∧
      (∀ x : α, Filter.Tendsto (fun n : ℕ => F.h i (((F.f i)^[n]) x) / ((d₀ : ℝ) ^ n))
        Filter.atTop (nhds (F.hat i x))) ∧
      (∀ T : Finset α, F.bad i T ≤ 2 * (d₀ : ℝ) * (F.H i - 1) + Real.log (Nat.factorial (2 * d₀) : ℝ)))
    (primitive : ∀ D₀ : ℕ, 1 ≤ D₀ → ∀ b₀ : ℝ, 1 ≤ b₀ → ∀ i : ι, F.degree i ≤ D₀ →
      ∀ T : Finset α, (∀ x ∈ T, F.h i x ≤ b₀ * F.H i) → ∃ t : ℝ, 0 ≤ t ∧
        t ≤ (D₀ : ℝ) * (b₀ * F.H i + 2 * Real.log ((D₀ : ℝ) + 1)) + Real.log ((D₀ : ℝ) + 1) ∧
        F.disc i T ≤ ((D₀ : ℝ) - 1) * (Real.log 2 + 2 * ((D₀ : ℝ) + 1) * t))
    (encode : ∀ (D₀ : ℕ) (L₀ : ℝ) (U : ℕ), 1 ≤ D₀ → 0 ≤ L₀ →
      ((2 : ℝ) ^ D₀) * Real.exp ((D₀ : ℝ) * L₀) < (U : ℝ) → ∀ i : ι, F.degree i ≤ D₀ →
      ∀ S : Finset α, (∀ x ∈ S, F.h i x ≤ L₀) →
        Nonempty (S ↪ Option ((Fin (D₀ + 1) → Fin (2 * U + 1)) × Fin D₀)))
    (row : ι → Finset α → α → ℕ → ℝ)
    (comparison : ∀ i T, 2 ≤ F.deg i → ∀ x ∈ T, ∀ r : ℕ,
      row i T x r ≤ ((F.deg i : ℝ) ^ r) * F.hat i x + LineFamily.resultantA (F.deg i) * F.H i)
    (localData : ∀ i T, 2 ≤ F.deg i → ∀ k : ℕ, 1 ≤ k → ∀ Q : Finset α, Q ⊆ T → Q.card = F.deg i ^ k →
      (∀ w : ℕ, 0 ≤ F.defect i T k Q w ∧ (w ∉ F.badPlaces i T → F.basisVal i T k w = 0)) ∧
      ∃ (W : Finset ℕ) (wt : ℕ → ℝ) (arch : ℝ),
        (∀ w : ℕ, 0 ≤ wt w) ∧
        - Real.log (Nat.factorial (F.deg i ^ k) : ℝ) ≤ arch ∧
        Q.sum (fun x => Q.sum (fun y => F.e i T x y)) =
          2 * (W.filter (fun w => w ∉ F.badPlaces i T)).sum (fun w => wt w * F.defect i T k Q w) ∧
        W.sum (fun w => wt w * F.defect i T k Q w) + arch =
          ((F.deg i : ℝ) - 1) * Q.sum (fun x => (Finset.range k).sum (fun r => row i T x r)))
    (minors : ∀ i (a₀ : Fin 3 ↪ α), 2 ≤ F.deg i → ∀ S : Finset α, S.card = 2 * F.deg i + 1 →
      ∃ (W : Finset ℕ) (coeff loss : ℕ → ℝ) (mrow : ℕ → α → ℝ),
        F.H i - 1 ≤ W.sum coeff ∧
        W.sum loss ≤ 1 ∧
        (∀ w ∈ W, coeff w ≤ S.sum (fun x => mrow w x) +
          loss w * Real.log (Nat.factorial (2 * F.deg i + 1) : ℝ)) ∧
        (∀ x ∈ S, W.sum (fun w => mrow w x) =
          (F.deg i : ℝ) * F.frame i a₀ x + F.frame i a₀ (F.f i x)))
    (hD : 1 ≤ a * b * D) (deg : Fin s → ℕ) (hd : ∀ i, 2 ≤ deg i) :
    ∃ B_bound, LineBound F B_bound ∧ ∀ (T : Finset γ) (lift : γ → Fin s → β) (g : Fin s → β → β),
      Set.InjOn lift ↑T →
      (∀ x ∈ T, ∀ i, OnLine F (deg i) (a * b * D) (Set.range fun j : ℕ => (g i)^[j] (lift x i))) →
      (∀ (i : Fin s) (u v : ℕ), u < v → ∃ U : Finset β,
        U.card ≤ deg i ^ u + deg i ^ v ∧ ∀ z, (g i)^[u] z = (g i)^[v] z → z ∈ U) →
      ((∀ i, OnLine F (deg i) (a * b * D) ((fun x => lift x i) '' (T : Set γ))) →
        T.card ≤ (Finset.univ : Finset (Fin s)).prod (fun i => B_bound (deg i) (a * b * D))) ∧
      T.card ≤ (Finset.univ : Finset (Fin s)).prod (fun i => tailBound (deg i) (B_bound (deg i) (a * b * D))) :=
  harvest_finite_factor_preper harvestedCommunityBundle F L truncated model primitive
    encode row comparison localData minors hD deg hd

end
end MortonSilverman1D.Community
