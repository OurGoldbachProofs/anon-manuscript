import MortonSilverman1D.MainAssembly
import MortonSilverman1D.Community.HarvestStatements

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Typed harvest bundle and assembly bridge for `MortonSilverman1D`.

Wires the 6 completed `L-erdos-ms19-*` community statements directly into
`MortonSilverman1D.CommunityInterfaces` and `MortonSilverman1D.MainAssembly`
(`theorem1_small_points_bound`, `theorem1_morton_silverman_preper`,
`theorem1_dynamical_lang_gap`, `theorem8_flag_tower_preper`,
`corollary9_finite_factor_preper`, and `theorem11_quadratic_period_finiteness`).
-/

namespace MortonSilverman1D.Community

noncomputable section

/-- Typed bundle of all 6 completed community theorems for `MortonSilverman1D`. -/
structure CommunityHarvestBundle : Prop where
  h01 : Task01Stmt
  h02 : Task02Stmt
  h03 : Task03Stmt
  h04 : Task04Stmt
  h05 : Task05Stmt
  h06 : Task06Stmt

/-- Direct 6-argument constructor assembling `CommunityHarvestBundle` from harvested theorems. -/
theorem CommunityHarvestBundle.ofTasks
    (t01 : CommunitySegreHeightRamificationAndVojtaProductReductionStmt)
    (t02 : CommunitySylvesterResultantBezoutAndCanonicalHeightStmt)
    (t03 : CommunityMahlerVandermondeDiscriminantAndNorthcottCountStmt)
    (t04 : CommunityBakerHomogeneousIterateBasisAndCollisionDetStmt)
    (t05 : CommunityRationalFrameMinorInterpolationHeightStmt)
    (t06 : CommunityQuadraticHalfHeightHornerLatticeAndDynatomicStmt) :
    CommunityHarvestBundle :=
  ⟨t01, t02, t03, t04, t05, t06⟩

/-- Bridge 1: Discharges `VojtaProductInput` from `Task01Stmt`. -/
theorem glue_vojta_product_input (B : CommunityHarvestBundle)
    {K : Type} [Field K] [CharZero K] {β : ℕ → Type}
    (degree : ∀ m, β m → ℕ) (coord : ∀ m, β m → Fin m → K)
    (height : ∀ m, β m → Fin m → ℝ) (disc unionCount : ∀ m, β m → ℝ)
    (truncated : ∀ m D : ℕ, 1 ≤ m → 1 ≤ D → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, ∃ Z : Set (MvPolynomial (Fin m) ℚ), (∃ G ∈ Z, G ≠ 0) ∧
        ∀ x : β m, degree m x ≤ D → (∃ G ∈ Z, MvPolynomial.aeval (coord m x) G ≠ 0) →
          (Finset.univ.sum (fun i : Fin m => height m x i)) ≤
            disc m x + unionCount m x + ε * (Finset.univ.sum (fun i : Fin m => height m x i)) + C) :
    VojtaProductInput degree coord height disc unionCount :=
  B.h01.2.2 K β degree coord height disc unionCount truncated

/-- Bridge 2: Discharges `SylvesterBadPrimeAndHeightInput` from `Task02Stmt`. -/
theorem glue_sylvester_bad_prime_and_height_input (B : CommunityHarvestBundle)
    {ι α : Type} (deg : ι → ℕ) (H : ι → ℝ) (bad : ι → Finset α → ℝ)
    (h canonical : ι → α → ℝ) (f : ι → α → α)
    (model : ∀ i : ι, 2 ≤ deg i →
      let d : ℕ := deg i
      let R : ℝ := 2 * (d : ℝ) + Real.log (Nat.factorial (2 * d) : ℝ)
      1 ≤ H i ∧
      (∀ x : α, |h i (f i x) - (d : ℝ) * h i x| ≤ R * H i) ∧
      (∀ x : α, Filter.Tendsto (fun n : ℕ => h i (((f i)^[n]) x) / ((d : ℝ) ^ n))
        Filter.atTop (nhds (canonical i x))) ∧
      (∀ T : Finset α, bad i T ≤ 2 * (d : ℝ) * (H i - 1) + Real.log (Nat.factorial (2 * d) : ℝ))) :
    SylvesterBadPrimeAndHeightInput deg H bad h canonical :=
  B.h02.2 ι α deg H bad h canonical f model

/-- Bridge 3: Discharges `NonGrowingFieldDiscriminantInput` from `Task03Stmt`. -/
theorem glue_non_growing_field_discriminant_input (B : CommunityHarvestBundle)
    {ι α : Type} (degree : ι → ℕ) (H : ι → ℝ) (h : ι → α → ℝ) (disc : ι → Finset α → ℝ)
    (lower : ∀ i : ι, 1 ≤ H i)
    (primitive : ∀ D : ℕ, 1 ≤ D → ∀ b : ℝ, 1 ≤ b → ∀ i : ι, degree i ≤ D →
      ∀ T : Finset α, (∀ x ∈ T, h i x ≤ b * H i) → ∃ t : ℝ, 0 ≤ t ∧
        t ≤ (D : ℝ) * (b * H i + 2 * Real.log ((D : ℝ) + 1)) + Real.log ((D : ℝ) + 1) ∧
        disc i T ≤ ((D : ℝ) - 1) * (Real.log 2 + 2 * ((D : ℝ) + 1) * t))
    (encode : ∀ (D : ℕ) (L : ℝ) (U : ℕ), 1 ≤ D → 0 ≤ L →
      ((2 : ℝ) ^ D) * Real.exp ((D : ℝ) * L) < (U : ℝ) → ∀ i : ι, degree i ≤ D →
      ∀ S : Finset α, (∀ x ∈ S, h i x ≤ L) →
        Nonempty (S ↪ Option ((Fin (D + 1) → Fin (2 * U + 1)) × Fin D))) :
    NonGrowingFieldDiscriminantInput degree H h disc :=
  B.h03.2.2.2 ι α degree H h disc lower primitive encode

/-- Bridge 4: Discharges `BakerIterationDeterminantInput` from `Task04Stmt`. -/
theorem glue_baker_iteration_determinant_input (B : CommunityHarvestBundle)
    {α : Type} (d : ℕ) (A H : ℝ) (canonical : α → ℝ) (T : Finset α)
    (e : α → α → ℝ) (good : ℕ → Prop) [DecidablePred good]
    (basisVal : ℕ → ℕ → ℤ) (J : ℕ → Finset α → ℕ → ℝ) (row : α → ℕ → ℝ)
    (hd : 2 ≤ d)
    (comparison : ∀ x ∈ T, ∀ i : ℕ, row x i ≤ ((d : ℝ) ^ i) * canonical x + A * H)
    (localData : ∀ k : ℕ, 1 ≤ k → ∀ Q : Finset α, Q ⊆ T → Q.card = d ^ k →
      (∀ w : ℕ, 0 ≤ J k Q w ∧ (good w → basisVal k w = 0)) ∧
      ∃ (W : Finset ℕ) (weight : ℕ → ℝ) (arch : ℝ),
        (∀ w : ℕ, 0 ≤ weight w) ∧
        - Real.log (Nat.factorial (d ^ k) : ℝ) ≤ arch ∧
        Q.sum (fun x => Q.sum (fun y => e x y)) =
          2 * (W.filter good).sum (fun w => weight w * J k Q w) ∧
        W.sum (fun w => weight w * J k Q w) + arch =
          ((d : ℝ) - 1) * Q.sum (fun x => (Finset.range k).sum (fun i => row x i))) :
    BakerIterationDeterminantInput d A H canonical T e good basisVal J :=
  B.h04.2 α d A H canonical T e good basisVal J row hd comparison localData

/-- Bridge 5: Discharges `MinorHeightInterpolationInput` from `Task05Stmt`. -/
theorem glue_minor_height_interpolation_input (B : CommunityHarvestBundle)
    {α : Type} (d : ℕ) (H : ℝ) (f : α → α) (h : α → ℝ)
    (minors : ∀ S : Finset α, S.card = 2 * d + 1 →
      ∃ (W : Finset ℕ) (coeff loss : ℕ → ℝ) (row : ℕ → α → ℝ),
        H - 1 ≤ W.sum coeff ∧
        W.sum loss ≤ 1 ∧
        (∀ w ∈ W, coeff w ≤ S.sum (fun x => row w x) +
          loss w * Real.log (Nat.factorial (2 * d + 1) : ℝ)) ∧
        (∀ x ∈ S, W.sum (fun w => row w x) = (d : ℝ) * h x + h (f x))) :
    MinorHeightInterpolationInput d H f h :=
  B.h05.2 α d H f h minors

/-- Bridge 6: Discharges `QuadraticHalfHeightAndDynatomicInput` from `Task06Stmt`. -/
theorem glue_quadratic_half_height_and_dynatomic_input (B : CommunityHarvestBundle)
    {α : Type} (D : ℕ) (portrait : ℕ → ℕ → Set α) (disc hc : α → ℝ)
    (base : ℕ → ℝ) (slope : ℕ → ℕ → ℝ) (hD : 1 ≤ D)
    (half : ∃ L : ℝ, 0 ≤ L ∧ ∀ m n : ℕ, 1 ≤ n → ∀ x ∈ portrait m n, ∃ t : ℝ,
      t ≤ hc x / 2 + L ∧ disc x ≤ ((D : ℝ) - 1) * (2 * t + Real.log 2))
    (ram : ∀ n : ℕ, 1 ≤ n → slope 0 n = base n ∧ slope 1 n = base n ∧
      ∀ m : ℕ, 1 ≤ m → slope m n + 1 / 2 ≤ slope (m + 1) n)
    (curve : ∀ m n : ℕ, 1 ≤ n → ∀ s : ℝ, 0 < s → s < slope m n →
      ∃ (C : ℝ) (E : Set α), E.Finite ∧ ∀ x ∈ portrait m n, x ∉ E →
        s * hc x ≤ disc x + C)
    (north : ∀ m n : ℕ, 1 ≤ n → ∀ L : ℝ, {x ∈ portrait m n | hc x ≤ L}.Finite) :
    QuadraticHalfHeightAndDynatomicInput D portrait disc hc base slope :=
  B.h06.2.2.2 α D portrait disc hc base slope hD half ram curve north

/-- Main Assembly Closure for Theorem 1 (full 1D Morton–Silverman preperiodic bound
and field-uniform dynamical Lang height gap) from `CommunityHarvestBundle`. -/
theorem harvest_full_morton_silverman_and_dynamical_lang
    (B : CommunityHarvestBundle)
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
            a / (d : ℝ) ^ B_gap * F.H i < F.hat i x) := by
  classical
  have h_vojta : F.productInput :=
    glue_vojta_product_input B (K := K) (β := Sample ι α) (fun _ s => F.degree s.idx)
      (fun _ s j => F.coord s.idx (anchors s.anchor) (s.x j))
      (fun _ s j => F.frame s.idx (anchors s.anchor) (s.x j))
      (fun _ s => F.disc s.idx s.T) F.unionCount truncated
  have h_syl : SylvesterBadPrimeAndHeightInput F.deg F.H F.bad F.h F.hat :=
    glue_sylvester_bad_prime_and_height_input B F.deg F.H F.bad F.h F.hat F.f model
  have h_field : NonGrowingFieldDiscriminantInput F.degree F.H F.h F.disc :=
    glue_non_growing_field_discriminant_input B F.degree F.H F.h F.disc L.height primitive encode
  have h_baker : F.Baker := fun i T hd =>
    glue_baker_iteration_determinant_input B (F.deg i) (LineFamily.resultantA (F.deg i)) (F.H i)
      (F.hat i) T (F.e i T) (fun w => w ∉ F.badPlaces i T) (F.basisVal i T) (F.defect i T)
      (row i T) hd (comparison i T hd) (localData i T hd)
  have h_minor : F.Minor := fun i a hd =>
    glue_minor_height_interpolation_input B (F.deg i) (F.H i) (F.f i) (F.frame i a)
      (minors i a hd)
  exact ⟨theorem1_morton_silverman_preper F L h_vojta h_syl h_field h_baker h_minor,
    fun d D hd hD => theorem1_dynamical_lang_gap F L h_vojta h_syl h_field h_baker h_minor d D hd hD⟩

/-- Main Assembly Closure for Theorem 11 (quadratic bounded-degree dynatomic finiteness)
combining all 6 bridges of `CommunityHarvestBundle`. -/
theorem harvest_quadratic_period_finiteness
    (B : CommunityHarvestBundle)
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
    {x | ∃ m n, 1 ≤ n ∧ QuadraticRange D m n ∧ x ∈ portrait m n}.Finite := by
  classical
  have h_vojta : F.productInput :=
    glue_vojta_product_input B (K := K) (β := Sample ι α) (fun _ s => F.degree s.idx)
      (fun _ s j => F.coord s.idx (anchors s.anchor) (s.x j))
      (fun _ s j => F.frame s.idx (anchors s.anchor) (s.x j))
      (fun _ s => F.disc s.idx s.T) F.unionCount truncated
  have h_syl : SylvesterBadPrimeAndHeightInput F.deg F.H F.bad F.h F.hat :=
    glue_sylvester_bad_prime_and_height_input B F.deg F.H F.bad F.h F.hat F.f model
  have h_field : NonGrowingFieldDiscriminantInput F.degree F.H F.h F.disc :=
    glue_non_growing_field_discriminant_input B F.degree F.H F.h F.disc L.height primitive encode
  have h_baker : F.Baker := fun i T hd =>
    glue_baker_iteration_determinant_input B (F.deg i) (LineFamily.resultantA (F.deg i)) (F.H i)
      (F.hat i) T (F.e i T) (fun w => w ∉ F.badPlaces i T) (F.basisVal i T) (F.defect i T)
      (row i T) hd (comparison i T hd) (localData i T hd)
  have h_minor : F.Minor := fun i a hd =>
    glue_minor_height_interpolation_input B (F.deg i) (F.H i) (F.f i) (F.frame i a)
      (minors i a hd)
  have h_quad : QuadraticHalfHeightAndDynatomicInput D portrait disc hc bmSigma slope :=
    glue_quadratic_half_height_and_dynatomic_input B D portrait disc hc bmSigma slope
      hD half ram curve north
  exact theorem11_quadratic_period_finiteness F L h_vojta h_syl h_field h_baker h_minor
    hD portrait disc hc slope h_quad realize

/-- Main Assembly Closure for Theorem 8 (projection-flag tower uniform preperiodic bound)
from `CommunityHarvestBundle`. -/
theorem harvest_flag_tower_preper
    (B : CommunityHarvestBundle)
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
      (T N).card ≤ towerBound B_bound d D N := by
  classical
  have h_vojta : F.productInput :=
    glue_vojta_product_input B (K := K) (β := Sample ι α) (fun _ s => F.degree s.idx)
      (fun _ s j => F.coord s.idx (anchors s.anchor) (s.x j))
      (fun _ s j => F.frame s.idx (anchors s.anchor) (s.x j))
      (fun _ s => F.disc s.idx s.T) F.unionCount truncated
  have h_syl : SylvesterBadPrimeAndHeightInput F.deg F.H F.bad F.h F.hat :=
    glue_sylvester_bad_prime_and_height_input B F.deg F.H F.bad F.h F.hat F.f model
  have h_field : NonGrowingFieldDiscriminantInput F.degree F.H F.h F.disc :=
    glue_non_growing_field_discriminant_input B F.degree F.H F.h F.disc L.height primitive encode
  have h_baker : F.Baker := fun i T hd' =>
    glue_baker_iteration_determinant_input B (F.deg i) (LineFamily.resultantA (F.deg i)) (F.H i)
      (F.hat i) T (F.e i T) (fun w => w ∉ F.badPlaces i T) (F.basisVal i T) (F.defect i T)
      (row i T) hd' (comparison i T hd') (localData i T hd')
  have h_minor : F.Minor := fun i a hd' =>
    glue_minor_height_interpolation_input B (F.deg i) (F.H i) (F.f i) (F.frame i a)
      (minors i a hd')
  exact theorem8_flag_tower_preper F L h_vojta h_syl h_field h_baker h_minor hd hD

/-- Main Assembly Closure for Corollary 9 (finite-factor uniform preperiodic bound)
from `CommunityHarvestBundle`. -/
theorem harvest_finite_factor_preper
    (B : CommunityHarvestBundle)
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
      T.card ≤ (Finset.univ : Finset (Fin s)).prod (fun i => tailBound (deg i) (B_bound (deg i) (a * b * D))) := by
  classical
  have h_vojta : F.productInput :=
    glue_vojta_product_input B (K := K) (β := Sample ι α) (fun _ s₀ => F.degree s₀.idx)
      (fun _ s₀ j => F.coord s₀.idx (anchors s₀.anchor) (s₀.x j))
      (fun _ s₀ j => F.frame s₀.idx (anchors s₀.anchor) (s₀.x j))
      (fun _ s₀ => F.disc s₀.idx s₀.T) F.unionCount truncated
  have h_syl : SylvesterBadPrimeAndHeightInput F.deg F.H F.bad F.h F.hat :=
    glue_sylvester_bad_prime_and_height_input B F.deg F.H F.bad F.h F.hat F.f model
  have h_field : NonGrowingFieldDiscriminantInput F.degree F.H F.h F.disc :=
    glue_non_growing_field_discriminant_input B F.degree F.H F.h F.disc L.height primitive encode
  have h_baker : F.Baker := fun i T hd' =>
    glue_baker_iteration_determinant_input B (F.deg i) (LineFamily.resultantA (F.deg i)) (F.H i)
      (F.hat i) T (F.e i T) (fun w => w ∉ F.badPlaces i T) (F.basisVal i T) (F.defect i T)
      (row i T) hd' (comparison i T hd') (localData i T hd')
  have h_minor : F.Minor := fun i a₀ hd' =>
    glue_minor_height_interpolation_input B (F.deg i) (F.H i) (F.f i) (F.frame i a₀)
      (minors i a₀ hd')
  exact corollary9_finite_factor_preper F L h_vojta h_syl h_field h_baker h_minor hD deg hd

end
end MortonSilverman1D.Community
