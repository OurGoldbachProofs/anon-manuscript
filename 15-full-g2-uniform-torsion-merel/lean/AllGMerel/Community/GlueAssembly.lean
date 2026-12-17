import AllGMerel.MainAssembly
import AllGMerel.Community.HarvestStatements

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Typed harvest bundle and assembly bridge for `AllGMerel`.

Wires the 6 completed `L-erdos-ms15-*` community statements directly into
`AllGMerel.CommunityInterfaces` and `AllGMerel.MainAssembly`
(`theorem1_all_g_general_merel`, `theorem1_g3_merel`, `theorem1_g4_merel`,
`theorem2_u3_direct_zarhin_slice`, `theorem3_m1_m2_stage1_mass_and_order_control`,
and `theorem4_exact_iff_cyclic_classification`).
-/

namespace AllGMerel.Community

noncomputable section

/-- Typed bundle of all 6 completed community theorems for `AllGMerel`. -/
structure CommunityHarvestBundle : Prop where
  h01 : Task01Stmt
  h02 : Task02Stmt
  h03 : Task03Stmt
  h04 : Task04Stmt
  h05 : Task05Stmt
  h06 : Task06Stmt

/-- Direct 6-argument constructor assembling `CommunityHarvestBundle` from harvested theorems. -/
theorem CommunityHarvestBundle.ofTasks
    (t01 : CommunityBailyBorelCyclotomicStrataAndZarhinSliceStmt)
    (t02 : CommunityGlFqCardinalityAdelicCosetIndexAndZarhinMassStmt)
    (t03 : CommunityPrasadParahoricMassExponentsAndM1FinitenessStmt)
    (t04 : CommunityHyperbolicRootGenerationAdjugateSpanAndM2OrderStmt)
    (t05 : CommunityMoritaColumnIntersectionAndCommonMultiplicityLatticeStmt)
    (t06 : CommunityMaximalCMGoodReductionWeilAndGaussianCyclicStmt) :
    CommunityHarvestBundle :=
  ⟨t01, t02, t03, t04, t05, t06⟩

/-- Bridge 1: Discharges `UniformPPAVModuliFinitenessInput` from `Task01Stmt`. -/
theorem glue_uniform_ppav_moduli_finiteness_input (B : CommunityHarvestBundle)
    {ιF P : Type} (fieldDeg : ιF → ℕ) (hasRootOfUnity : ℕ → ιF → Prop)
    (ppavPts : ℕ → ℕ → ιF → Set P)
    (pointwiseGeM : ∀ h N : ℕ, 1 ≤ h → Nat.Prime N → 12 * h < N →
      ∀ L : ιF, hasRootOfUnity N L → (ppavPts h N L).Finite)
    (degMultiple : ∀ N : ℕ, Nat.Prime N → ∀ L : ιF,
      hasRootOfUnity N L → ∃ e : ℕ, 1 ≤ e ∧ fieldDeg L = e * (N - 1))
    (fiberPowerBound : ∀ h N e : ℕ, 1 ≤ h → Nat.Prime N → 12 * h < N → 1 ≤ e →
      ∃ U_e : ℕ, ∀ L : ιF, fieldDeg L = e * (N - 1) → hasRootOfUnity N L →
        Nat.card (ppavPts h N L) ≤ U_e) :
    UniformPPAVModuliFinitenessInput fieldDeg hasRootOfUnity ppavPts :=
  B.h01.2.2 ιF P fieldDeg hasRootOfUnity ppavPts pointwiseGeM degMultiple fiberPowerBound

/-- Bridge 2: Discharges `UniversalAdelicZarhinMassInput` from `Task02Stmt`. -/
theorem glue_universal_adelic_zarhin_mass_input (B : CommunityHarvestBundle)
    {α : Type} (varDim baseDeg orthBlocks numBlocks compactIdx : α → ℕ)
    (zarhinMass : α → ℝ) (blockMass : α → ℕ → ℝ) (U : ℕ → ℕ → ℕ → ℕ)
    (U_pos : ∀ h N D : ℕ, 1 ≤ h → Nat.Prime N → 12 * h < N → 1 ≤ D → 1 ≤ U h N D)
    (doubleCosetBound : ∀ s d N : ℕ, 1 ≤ s → 1 ≤ d → Nat.Prime N → 96 * s < N →
      let gl2s : ℕ := (Finset.univ : Finset (Fin (2 * s))).prod (fun i => N ^ (2 * s) - N ^ (i : ℕ))
      let gl16sN : ℕ := (Finset.univ : Finset (Fin (16 * s))).prod (fun i => N ^ (16 * s) - N ^ (i : ℕ))
      let gl16s3 : ℕ := (Finset.univ : Finset (Fin (16 * s))).prod (fun i => 3 ^ (16 * s) - 3 ^ (i : ℕ))
      let DN : ℕ := d * (N - 1) * gl2s
      let Cs : ℕ := 2 ^ s * gl16sN * U (8 * s) N DN
      ∀ X : α, varDim X = s → baseDeg X ≤ d →
        orthBlocks X ≤ s ∧ 0 < zarhinMass X ∧ zarhinMass X ≤ (Cs : ℝ) ∧
        zarhinMass X =
          (compactIdx X : ℝ) * (Finset.range (numBlocks X)).prod (fun j => blockMass X j) ∧
        1 ≤ compactIdx X ∧ compactIdx X ≤ gl16s3 * Cs) :
    UniversalAdelicZarhinMassInput varDim baseDeg orthBlocks numBlocks compactIdx
      zarhinMass blockMass U :=
  B.h02.2.2 α varDim baseDeg orthBlocks numBlocks compactIdx zarhinMass blockMass U
    U_pos doubleCosetBound

/-- Bridge 3: Discharges `PrasadLocalMassBoundsInput` from `Task03Stmt`. -/
theorem glue_prasad_local_mass_bounds_input (B : CommunityHarvestBundle)
    {β γ : Type} (albertType : β → Fin 4)
    (dimCap blockRank centerDeg discF discE : β → ℕ)
    (badPlaces : β → Finset ℕ) (archConst blockMass : β → ℝ)
    (localFactor : β → ℕ → ℝ) (algClass : β → γ)
    (prasadRaw : ∀ b : β,
      1 ≤ dimCap b ∧ 1 ≤ blockRank b ∧ 1 ≤ centerDeg b ∧ centerDeg b ≤ 2 * dimCap b ∧
      1 ≤ discF b ∧ 1 ≤ discE b ∧ 0 < archConst b ∧
      (∀ q ∈ badPlaces b, 2 ≤ q ∧
        ((q : ℝ) ^ (blockRank b + 1)) / ((q : ℝ) + 1) ≤ localFactor b q) ∧
      (match (albertType b : ℕ) with
       | 0 => archConst b * (2 : ℝ) ^ (-(2 * (centerDeg b : ℤ))) *
              (discF b : ℝ) ^ ((blockRank b * (2 * blockRank b - 1) : ℕ) / 2) *
              (badPlaces b).prod (fun q => localFactor b q) ≤ blockMass b
       | 1 => archConst b * (2 : ℝ) ^ (-(2 * (centerDeg b : ℤ))) *
              (discF b : ℝ) ^ ((blockRank b * (2 * blockRank b - 1) : ℕ) / 2) *
              (badPlaces b).prod (fun q => localFactor b q) ≤ blockMass b
       | 2 => archConst b *
              (discF b : ℝ) ^ ((blockRank b * (2 * blockRank b + 1) : ℕ) / 2) *
              (badPlaces b).prod (fun q => localFactor b q) ≤ blockMass b
       | _ => archConst b *
              (discF b : ℝ) ^ (((blockRank b ^ 2 - 1 : ℕ) / 2 : ℕ)) *
              (badPlaces b).prod (fun q => localFactor b q) ≤ blockMass b))
    (archFloor : ∀ s : ℕ, 1 ≤ s → ∃ a_min : ℝ, 0 < a_min ∧ ∀ b : β, dimCap b ≤ s → a_min ≤ archConst b)
    (discBounds : ∀ s : ℕ, 1 ≤ s → ∀ C : ℝ, 0 < C →
      ∃ D_max : ℕ, ∀ b : β, dimCap b ≤ s → blockMass b ≤ C →
        discF b ≤ D_max ∧ discE b ≤ D_max)
    (finiteClasses : ∀ s D_max Q_max : ℕ,
      ({c : γ | ∃ b : β, dimCap b ≤ s ∧ discF b ≤ D_max ∧ discE b ≤ D_max ∧
        badPlaces b ⊆ Finset.Icc 2 Q_max ∧ algClass b = c}).Finite) :
    PrasadLocalMassBoundsInput albertType dimCap blockRank centerDeg discF discE
      badPlaces archConst blockMass localFactor algClass :=
  B.h03.2.2 β γ albertType dimCap blockRank centerDeg discF discE badPlaces
    archConst blockMass localFactor algClass prasadRaw archFloor discBounds finiteClasses

/-- Bridge 4: Discharges `NonCommutativeOrderControlInput` from `Task04Stmt`. -/
theorem glue_noncommutative_order_control_input (B : CommunityHarvestBundle)
    {α : Type} (varDim baseDeg : α → ℕ) (orderControlled : α → ℕ → ℕ → Prop)
    (largePrimeZeroError : ∀ s d : ℕ, 1 ≤ s → 1 ≤ d →
      ∃ p₀ : ℕ, ∀ X : α, varDim X = s → baseDeg X ≤ d →
        ∀ p : ℕ, Nat.Prime p → p₀ < p → orderControlled X p 0)
    (smallPrimeBoundedExp : ∀ s d p₀ : ℕ, 1 ≤ s → 1 ≤ d →
      ∃ cFun : ℕ → ℕ, ∀ X : α, varDim X = s → baseDeg X ≤ d →
        ∀ p : ℕ, Nat.Prime p → p ≤ p₀ → orderControlled X p (cFun p)) :
    NonCommutativeOrderControlInput varDim baseDeg orderControlled :=
  B.h04.2.2 α varDim baseDeg orderControlled largePrimeZeroError smallPrimeBoundedExp

/-- Bridge 5: Discharges `MoritaExtensionLatticeDecompositionInput` from `Task05Stmt`. -/
theorem glue_morita_extension_lattice_decomposition_input (B : CommunityHarvestBundle)
    {α ιC : Type} (varDim baseDeg nD d0 : α → ℕ) (isKSimple : α → Prop)
    (validCyclic : α → ιC → Prop) (cyclicOrd : α → ιC → ℕ)
    (prodWithQuot : α → ιC → α) (orderControlled : α → ℕ → ℕ → Prop)
    (productInvariants : ∀ A : α, ∀ C : ιC, isKSimple A → validCyclic A C →
      varDim (prodWithQuot A C) = 2 * varDim A ∧
      baseDeg (prodWithQuot A C) ≤ baseDeg A ∧
      1 ≤ cyclicOrd A C)
    (moritaOneColModel : ∀ A : α, ∀ C : ιC, isKSimple A → validCyclic A C →
      ∀ p c : ℕ, Nat.Prime p → orderControlled (prodWithQuot A C) p c →
        ∃ (V : Type) (_ : AddCommGroup V) (T T' T₁ T₂ : AddSubgroup V),
          T ≤ T' ∧ T ≤ T₁ ∧ (∀ x ∈ T₁, (p ^ c) • x ∈ T) ∧
          T' ≤ T₂ ∧ (∀ x ∈ T₂, (p ^ c) • x ∈ T') ∧
          IsAddCyclic (T' ⧸ T.comap T'.subtype) ∧
          Nat.card (T' ⧸ T.comap T'.subtype) = p ^ ((cyclicOrd A C).factorization p) ∧
          (¬ (∀ x ∈ T₂, (p ^ c) • x ∈ T₁) →
            ∃ (W : Type) (_ : AddCommGroup W) (B₁ B₂ : AddSubgroup W)
              (r t f_w : ℕ) (π_w : V →+ (Fin (nD A * r) → W)),
              1 ≤ r ∧ 1 ≤ t ∧ 1 ≤ f_w ∧ r * t = d0 A ∧
              T₁.map π_w = AddSubgroup.pi Set.univ (fun _ => B₁) ∧
              T₂.map π_w = AddSubgroup.pi Set.univ (fun _ => B₂) ∧
              ∃ ψ : ↥(B₂.map (nsmulAddMonoidHom (p ^ c)) ⊔ B₁) ⧸
                      B₁.comap (B₂.map (nsmulAddMonoidHom (p ^ c)) ⊔ B₁).subtype →+
                    (Fin (t * f_w) → ZMod p),
                Function.Surjective ψ)) :
    MoritaExtensionLatticeDecompositionInput varDim baseDeg nD d0 isKSimple
      validCyclic cyclicOrd prodWithQuot orderControlled :=
  B.h05.2 α ιC varDim baseDeg nD d0 isKSimple validCyclic cyclicOrd prodWithQuot
    orderControlled productInvariants moritaOneColModel

/-- Bridge 6: Discharges `MaximalCMGoodReductionWeilInput` from `Task06Stmt`. -/
theorem glue_maximal_cm_good_reduction_weil_input (B : CommunityHarvestBundle)
    {α : Type} (varDim baseDeg nD d0 torsCard torsOdd torsTwo : α → ℕ)
    (isGeomSimple : α → Prop) (toricRank : α → ℕ → ℕ)
    (toricModuleRank : ∀ A : α, 1 ≤ varDim A → isGeomSimple A → nD A * d0 A = 1 →
      ∀ v : ℕ, toricRank A v ≤ varDim A ∧ ∃ m_v : ℕ, toricRank A v = 2 * varDim A * m_v)
    (twoPlaceFrobenius : ∀ A : α, 1 ≤ varDim A → isGeomSimple A → nD A * d0 A = 1 →
      (∀ v : ℕ, toricRank A v = 0) →
      let g := varDim A
      let d'' := baseDeg A * (Finset.univ : Finset (Fin (2 * g))).prod (fun i => 5 ^ (2 * g) - 5 ^ (i : ℕ))
      torsCard A = torsOdd A * torsTwo A ∧
      ∃ (d₂ d₃ : ℕ) (eig₂ eig₃ : Fin (2 * g) → ℂ),
        d₂ ≤ d'' ∧ d₃ ≤ d'' ∧
        (∀ j : Fin (2 * g), ‖eig₂ j‖ = (2 : ℝ) ^ ((d₂ : ℝ) / 2)) ∧
        (∀ j : Fin (2 * g), ‖eig₃ j‖ = (3 : ℝ) ^ ((d₃ : ℝ) / 2)) ∧
        (torsOdd A : ℝ) ≤ ‖(Finset.univ : Finset (Fin (2 * g))).prod (fun j => (1 : ℂ) - eig₂ j)‖ ∧
        (torsTwo A : ℝ) ≤ ‖(Finset.univ : Finset (Fin (2 * g))).prod (fun j => (1 : ℂ) - eig₃ j)‖) :
    MaximalCMGoodReductionWeilInput varDim baseDeg nD d0 torsCard torsOdd torsTwo
      isGeomSimple toricRank :=
  B.h06.2.2 α varDim baseDeg nD d0 torsCard torsOdd torsTwo isGeomSimple toricRank
    toricModuleRank twoPlaceFrobenius

/-- Main Assembly Closure bridging `CommunityHarvestBundle` directly into:
1. `theorem1_all_g_general_merel` (all-dimension `g ≥ 1` uniform torsion),
2. `theorem3_m1_m2_stage1_mass_and_order_control` (Stage 1 mass, M1 finiteness, M2 order control),
3. `theorem4_exact_iff_cyclic_classification` (exact iff Galois-stable cyclic classification). -/
theorem harvest_all_g_merel_stage1_and_cyclic_classification
    (B : CommunityHarvestBundle)
    (F : AbelianVarietyFamily) (hL : F.Laws) (U : ℕ → ℕ → ℕ → ℕ)
    (pointwiseGeM : ∀ h N : ℕ, 1 ≤ h → Nat.Prime N → 12 * h < N →
      ∀ L : F.ιF, F.hasRootOfUnity N L → (F.ppavPts h N L).Finite)
    (degMultiple : ∀ N : ℕ, Nat.Prime N → ∀ L : F.ιF,
      F.hasRootOfUnity N L → ∃ e : ℕ, 1 ≤ e ∧ F.fieldDeg L = e * (N - 1))
    (fiberPowerBound : ∀ h N e : ℕ, 1 ≤ h → Nat.Prime N → 12 * h < N → 1 ≤ e →
      ∃ U_e : ℕ, ∀ L : F.ιF, F.fieldDeg L = e * (N - 1) → F.hasRootOfUnity N L →
        Nat.card (F.ppavPts h N L) ≤ U_e)
    (U_pos : ∀ h N D : ℕ, 1 ≤ h → Nat.Prime N → 12 * h < N → 1 ≤ D → 1 ≤ U h N D)
    (doubleCosetBound : ∀ s d N : ℕ, 1 ≤ s → 1 ≤ d → Nat.Prime N → 96 * s < N →
      let gl2s : ℕ := (Finset.univ : Finset (Fin (2 * s))).prod (fun i => N ^ (2 * s) - N ^ (i : ℕ))
      let gl16sN : ℕ := (Finset.univ : Finset (Fin (16 * s))).prod (fun i => N ^ (16 * s) - N ^ (i : ℕ))
      let gl16s3 : ℕ := (Finset.univ : Finset (Fin (16 * s))).prod (fun i => 3 ^ (16 * s) - 3 ^ (i : ℕ))
      let DN : ℕ := d * (N - 1) * gl2s
      let Cs : ℕ := 2 ^ s * gl16sN * U (8 * s) N DN
      ∀ X : F.α, F.varDim X = s → F.baseDeg X ≤ d →
        F.orthBlocks X ≤ s ∧ 0 < F.zarhinMass X ∧ F.zarhinMass X ≤ (Cs : ℝ) ∧
        F.zarhinMass X =
          (F.compactIdx X : ℝ) * (Finset.range (F.numBlocks X)).prod (fun j => F.blockMass X j) ∧
        1 ≤ F.compactIdx X ∧ F.compactIdx X ≤ gl16s3 * Cs)
    (prasadRaw : ∀ b : F.β,
      1 ≤ F.dimCap b ∧ 1 ≤ F.blockRank b ∧ 1 ≤ F.centerDeg b ∧ F.centerDeg b ≤ 2 * F.dimCap b ∧
      1 ≤ F.discF b ∧ 1 ≤ F.discE b ∧ 0 < F.archConst b ∧
      (∀ q ∈ F.badPlaces b, 2 ≤ q ∧
        ((q : ℝ) ^ (F.blockRank b + 1)) / ((q : ℝ) + 1) ≤ F.localFactor b q) ∧
      (match (F.albertType b : ℕ) with
       | 0 => F.archConst b * (2 : ℝ) ^ (-(2 * (F.centerDeg b : ℤ))) *
              (F.discF b : ℝ) ^ ((F.blockRank b * (2 * F.blockRank b - 1) : ℕ) / 2) *
              (F.badPlaces b).prod (fun q => F.localFactor b q) ≤ F.blockMassβ b
       | 1 => F.archConst b * (2 : ℝ) ^ (-(2 * (F.centerDeg b : ℤ))) *
              (F.discF b : ℝ) ^ ((F.blockRank b * (2 * F.blockRank b - 1) : ℕ) / 2) *
              (F.badPlaces b).prod (fun q => F.localFactor b q) ≤ F.blockMassβ b
       | 2 => F.archConst b *
              (F.discF b : ℝ) ^ ((F.blockRank b * (2 * F.blockRank b + 1) : ℕ) / 2) *
              (F.badPlaces b).prod (fun q => F.localFactor b q) ≤ F.blockMassβ b
       | _ => F.archConst b *
              (F.discF b : ℝ) ^ (((F.blockRank b ^ 2 - 1 : ℕ) / 2 : ℕ)) *
              (F.badPlaces b).prod (fun q => F.localFactor b q) ≤ F.blockMassβ b))
    (archFloor : ∀ s : ℕ, 1 ≤ s → ∃ a_min : ℝ, 0 < a_min ∧ ∀ b : F.β, F.dimCap b ≤ s → a_min ≤ F.archConst b)
    (discBounds : ∀ s : ℕ, 1 ≤ s → ∀ C : ℝ, 0 < C →
      ∃ D_max : ℕ, ∀ b : F.β, F.dimCap b ≤ s → F.blockMassβ b ≤ C →
        F.discF b ≤ D_max ∧ F.discE b ≤ D_max)
    (finiteClasses : ∀ s D_max Q_max : ℕ,
      ({c : F.γ | ∃ b : F.β, F.dimCap b ≤ s ∧ F.discF b ≤ D_max ∧ F.discE b ≤ D_max ∧
        F.badPlaces b ⊆ Finset.Icc 2 Q_max ∧ F.algClass b = c}).Finite)
    (largePrimeZeroError : ∀ s d : ℕ, 1 ≤ s → 1 ≤ d →
      ∃ p₀ : ℕ, ∀ X : F.α, F.varDim X = s → F.baseDeg X ≤ d →
        ∀ p : ℕ, Nat.Prime p → p₀ < p → F.orderControlled X p 0)
    (smallPrimeBoundedExp : ∀ s d p₀ : ℕ, 1 ≤ s → 1 ≤ d →
      ∃ cFun : ℕ → ℕ, ∀ X : F.α, F.varDim X = s → F.baseDeg X ≤ d →
        ∀ p : ℕ, Nat.Prime p → p ≤ p₀ → F.orderControlled X p (cFun p))
    (productInvariants : ∀ A : F.α, ∀ C : F.ιC, F.isKSimple A → F.validCyclic A C →
      F.varDim (F.prodWithQuot A C) = 2 * F.varDim A ∧
      F.baseDeg (F.prodWithQuot A C) ≤ F.baseDeg A ∧
      1 ≤ F.cyclicOrd A C)
    (moritaOneColModel : ∀ A : F.α, ∀ C : F.ιC, F.isKSimple A → F.validCyclic A C →
      ∀ p c : ℕ, Nat.Prime p → F.orderControlled (F.prodWithQuot A C) p c →
        ∃ (V : Type) (_ : AddCommGroup V) (T T' T₁ T₂ : AddSubgroup V),
          T ≤ T' ∧ T ≤ T₁ ∧ (∀ x ∈ T₁, (p ^ c) • x ∈ T) ∧
          T' ≤ T₂ ∧ (∀ x ∈ T₂, (p ^ c) • x ∈ T') ∧
          IsAddCyclic (T' ⧸ T.comap T'.subtype) ∧
          Nat.card (T' ⧸ T.comap T'.subtype) = p ^ ((F.cyclicOrd A C).factorization p) ∧
          (¬ (∀ x ∈ T₂, (p ^ c) • x ∈ T₁) →
            ∃ (W : Type) (_ : AddCommGroup W) (B₁ B₂ : AddSubgroup W)
              (r t f_w : ℕ) (π_w : V →+ (Fin (F.nD A * r) → W)),
              1 ≤ r ∧ 1 ≤ t ∧ 1 ≤ f_w ∧ r * t = F.d0 A ∧
              T₁.map π_w = AddSubgroup.pi Set.univ (fun _ => B₁) ∧
              T₂.map π_w = AddSubgroup.pi Set.univ (fun _ => B₂) ∧
              ∃ ψ : ↥(B₂.map (nsmulAddMonoidHom (p ^ c)) ⊔ B₁) ⧸
                      B₁.comap (B₂.map (nsmulAddMonoidHom (p ^ c)) ⊔ B₁).subtype →+
                    (Fin (t * f_w) → ZMod p),
                Function.Surjective ψ))
    (toricModuleRank : ∀ A : F.α, 1 ≤ F.varDim A → F.isGeomSimple A → F.nD A * F.d0 A = 1 →
      ∀ v : ℕ, F.toricRank A v ≤ F.varDim A ∧ ∃ m_v : ℕ, F.toricRank A v = 2 * F.varDim A * m_v)
    (twoPlaceFrobenius : ∀ A : F.α, 1 ≤ F.varDim A → F.isGeomSimple A → F.nD A * F.d0 A = 1 →
      (∀ v : ℕ, F.toricRank A v = 0) →
      let g := F.varDim A
      let d'' := F.baseDeg A * (Finset.univ : Finset (Fin (2 * g))).prod (fun i => 5 ^ (2 * g) - 5 ^ (i : ℕ))
      F.torsCard A = F.torsOdd A * F.torsTwo A ∧
      ∃ (d₂ d₃ : ℕ) (eig₂ eig₃ : Fin (2 * g) → ℂ),
        d₂ ≤ d'' ∧ d₃ ≤ d'' ∧
        (∀ j : Fin (2 * g), ‖eig₂ j‖ = (2 : ℝ) ^ ((d₂ : ℝ) / 2)) ∧
        (∀ j : Fin (2 * g), ‖eig₃ j‖ = (3 : ℝ) ^ ((d₃ : ℝ) / 2)) ∧
        (F.torsOdd A : ℝ) ≤ ‖(Finset.univ : Finset (Fin (2 * g))).prod (fun j => (1 : ℂ) - eig₂ j)‖ ∧
        (F.torsTwo A : ℝ) ≤ ‖(Finset.univ : Finset (Fin (2 * g))).prod (fun j => (1 : ℂ) - eig₃ j)‖) :
    (∀ g d : ℕ, 1 ≤ g → 1 ≤ d →
      ∃ B_tors : ℕ, 1 ≤ B_tors ∧
        ∀ A : F.α, F.varDim A = g → F.baseDeg A ≤ d → F.torsCard A ≤ B_tors) ∧
    (∀ s d : ℕ, 1 ≤ s → 1 ≤ d →
      ∃ (C_mass B_idx b p₀ : ℕ), 1 ≤ C_mass ∧ 1 ≤ B_idx ∧ 1 ≤ b ∧
        (∀ X : F.α, F.varDim X = s → F.baseDeg X ≤ d →
          F.zarhinMass X ≤ (C_mass : ℝ) ∧ F.compactIdx X ≤ B_idx) ∧
        ({c : F.γ | ∃ bk : F.β, F.dimCap bk ≤ s ∧ F.blockMassβ bk ≤ (C_mass : ℝ) ∧
          F.algClass bk = c}).Finite ∧
        (∀ p : ℕ, Nat.Prime p → p₀ < p → b.factorization p = 0) ∧
        (∀ X : F.α, F.varDim X = s → F.baseDeg X ≤ d →
          ∀ p : ℕ, Nat.Prime p → F.orderControlled X p (b.factorization p)) ∧
        (∃ N U_N : ℕ, Nat.Prime N ∧ 96 * s < N ∧ 1 ≤ U_N ∧
          ∀ L : F.ιF, F.fieldDeg L ≤ d → F.hasRootOfUnity N L →
            (F.ppavPts (8 * s) N L).Finite ∧ Nat.card (F.ppavPts (8 * s) N L) ≤ U_N)) ∧
    ((∀ g d : ℕ, 1 ≤ g → 1 ≤ d →
      ∃ M : ℕ, 1 ≤ M ∧
        ∀ A : F.α, F.varDim A = g → F.baseDeg A ≤ d → F.noMaximalCMFactor A →
          ∀ C : F.ιC, F.validCyclic A C → F.cyclicOrd A C ∣ M ∧ F.cyclicOrd A C ≤ M) ∧
     (∀ A : F.α, 1 ≤ F.varDim A → 1 ≤ F.baseDeg A →
      (F.noMaximalCMFactor A ↔ ∃ M : ℕ, ∀ C : F.ιC, F.validCyclic A C → F.cyclicOrd A C ≤ M))) := by
  have h1 : UniformPPAVModuliFinitenessInput F.fieldDeg F.hasRootOfUnity F.ppavPts :=
    glue_uniform_ppav_moduli_finiteness_input B F.fieldDeg F.hasRootOfUnity F.ppavPts
      pointwiseGeM degMultiple fiberPowerBound
  have h2 : UniversalAdelicZarhinMassInput F.varDim F.baseDeg F.orthBlocks F.numBlocks
      F.compactIdx F.zarhinMass F.blockMass U :=
    glue_universal_adelic_zarhin_mass_input B F.varDim F.baseDeg F.orthBlocks F.numBlocks
      F.compactIdx F.zarhinMass F.blockMass U U_pos doubleCosetBound
  have h3 : PrasadLocalMassBoundsInput F.albertType F.dimCap F.blockRank F.centerDeg
      F.discF F.discE F.badPlaces F.archConst F.blockMassβ F.localFactor F.algClass :=
    glue_prasad_local_mass_bounds_input B F.albertType F.dimCap F.blockRank F.centerDeg
      F.discF F.discE F.badPlaces F.archConst F.blockMassβ F.localFactor F.algClass
      prasadRaw archFloor discBounds finiteClasses
  have h4 : NonCommutativeOrderControlInput F.varDim F.baseDeg F.orderControlled :=
    glue_noncommutative_order_control_input B F.varDim F.baseDeg F.orderControlled
      largePrimeZeroError smallPrimeBoundedExp
  have h5 : MoritaExtensionLatticeDecompositionInput F.varDim F.baseDeg F.nD F.d0
      F.isKSimple F.validCyclic F.cyclicOrd F.prodWithQuot F.orderControlled :=
    glue_morita_extension_lattice_decomposition_input B F.varDim F.baseDeg F.nD F.d0
      F.isKSimple F.validCyclic F.cyclicOrd F.prodWithQuot F.orderControlled
      productInvariants moritaOneColModel
  have h6 : MaximalCMGoodReductionWeilInput F.varDim F.baseDeg F.nD F.d0 F.torsCard
      F.torsOdd F.torsTwo F.isGeomSimple F.toricRank :=
    glue_maximal_cm_good_reduction_weil_input B F.varDim F.baseDeg F.nD F.d0 F.torsCard
      F.torsOdd F.torsTwo F.isGeomSimple F.toricRank toricModuleRank twoPlaceFrobenius
  refine ⟨theorem1_all_g_general_merel F hL h4 h5 h6,
    fun s d hs hd => theorem3_m1_m2_stage1_mass_and_order_control F U h1 h2 h3 h4 hs hd,
    theorem4_exact_iff_cyclic_classification F hL h4 h5⟩

/-- U3 direct Zarhin slice closure bridging `Task01Stmt` into `theorem2_u3_direct_zarhin_slice`. -/
theorem harvest_u3_direct_zarhin_slice (B : CommunityHarvestBundle)
    {α ιC ιF P : Type}
    {varDim baseDeg nD dimD : α → ℕ}
    {validCyclic : α → ιC → Prop} {cyclicOrd : α → ιC → ℕ}
    {fieldDeg : ιF → ℕ} {hasRootOfUnity : ℕ → ιF → Prop}
    {ppavPts : ℕ → ℕ → ιF → Set P}
    (pointwiseGeM : ∀ h N : ℕ, 1 ≤ h → Nat.Prime N → 12 * h < N →
      ∀ L : ιF, hasRootOfUnity N L → (ppavPts h N L).Finite)
    (degMultiple : ∀ N : ℕ, Nat.Prime N → ∀ L : ιF,
      hasRootOfUnity N L → ∃ e : ℕ, 1 ≤ e ∧ fieldDeg L = e * (N - 1))
    (fiberPowerBound : ∀ h N e : ℕ, 1 ≤ h → Nat.Prime N → 12 * h < N → 1 ≤ e →
      ∃ U_e : ℕ, ∀ L : ιF, fieldDeg L = e * (N - 1) → hasRootOfUnity N L →
        Nat.card (ppavPts h N L) ≤ U_e)
    (hSlice : ∀ g d N : ℕ, 1 ≤ g → 1 ≤ d → Nat.Prime N → 768 * g < N →
      ∀ U_val : ℕ,
        (∀ L : ιF, fieldDeg L ≤ d * (N - 1) * glCard (2 * g) N → hasRootOfUnity N L →
          Nat.card (ppavPts (64 * g) N L) ≤ U_val) →
      ∀ A : α, varDim A = g → baseDeg A ≤ d → 3 ≤ nD A → 1 ≤ dimD A →
        ∀ C : ιC, validCyclic A C → 1 ≤ cyclicOrd A C ∧
          ∀ p : ℕ, Nat.Prime p → p ≠ N →
            p ^ ((cyclicOrd A C).factorization p) ≤ glCard (128 * g) 3 * U_val)
    {g d N₁ N₂ : ℕ} (hg : 1 ≤ g) (hd : 1 ≤ d)
    (hN₁ : Nat.Prime N₁) (hN₂ : Nat.Prime N₂) (hneq : N₁ ≠ N₂)
    (hgt₁ : 768 * g < N₁) (hgt₂ : 768 * g < N₂) :
    ∃ M₀ : ℕ, 1 ≤ M₀ ∧
      ∀ A : α, varDim A = g → baseDeg A ≤ d → 3 ≤ nD A → 1 ≤ dimD A →
        0 < (nD A - 2) * dimD A ∧
        ∀ C : ιC, validCyclic A C → cyclicOrd A C ∣ (Finset.Icc 1 M₀).lcm id :=
  theorem2_u3_direct_zarhin_slice
    (glue_uniform_ppav_moduli_finiteness_input B fieldDeg hasRootOfUnity ppavPts
      pointwiseGeM degMultiple fiberPowerBound)
    hSlice hg hd hN₁ hN₂ hneq hgt₁ hgt₂

end
end AllGMerel.Community
