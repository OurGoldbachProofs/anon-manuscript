import AllGMerel.Community.GlueAssembly
import AllGMerel.Community.Harvested.Ms15BailyBorelCyclotomicStrataAndZarhinSlice
import AllGMerel.Community.Harvested.Ms15GlFqCardinalityAdelicCosetIndexAndZarhinMass
import AllGMerel.Community.Harvested.Ms15PrasadParahoricMassExponentsAndM1Finiteness
import AllGMerel.Community.Harvested.Ms15HyperbolicRootGenerationAdjugateSpanAndM2Order
import AllGMerel.Community.Harvested.Ms15MoritaColumnIntersectionAndCommonMultiplicityLattice
import AllGMerel.Community.Harvested.Ms15MaximalCmGoodReductionWeilAndGaussianCyclic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Discharged `CommunityHarvestBundle` and closed-loop assembly wrappers for `AllGMerel`.

Instantiates `CommunityHarvestBundle` directly from the 6 community-proved theorems
stored verbatim in `AllGMerel.Community.Harvested.*`, eliminating the abstract
`CommunityHarvestBundle` parameter from the downstream assembly theorems.
-/

namespace AllGMerel.Community

noncomputable section

/-- Discharged bundle combining all 6 community-proved `L-erdos-ms15-*` theorems. -/
theorem harvestedCommunityBundle : CommunityHarvestBundle :=
  CommunityHarvestBundle.ofTasks
    Conjectures.Erdos.Ms15BailyBorelCyclotomicStrataAndZarhinSlice
    Conjectures.Erdos.Ms15GlFqCardinalityAdelicCosetIndexAndZarhinMass
    Conjectures.Erdos.Ms15PrasadParahoricMassExponentsAndM1Finiteness
    Conjectures.Erdos.Ms15HyperbolicRootGenerationAdjugateSpanAndM2Order
    Conjectures.Erdos.Ms15MoritaColumnIntersectionAndCommonMultiplicityLattice
    Conjectures.Erdos.Ms15MaximalCmGoodReductionWeilAndGaussianCyclic

/-- Closed-loop all-dimension Merel, Stage 1 mass/M1/M2 control, and exact iff cyclic
classification using `harvestedCommunityBundle`. -/
theorem harvested_all_g_merel_stage1_and_cyclic_classification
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
      (F.noMaximalCMFactor A ↔ ∃ M : ℕ, ∀ C : F.ιC, F.validCyclic A C → F.cyclicOrd A C ≤ M))) :=
  harvest_all_g_merel_stage1_and_cyclic_classification harvestedCommunityBundle F hL U
    pointwiseGeM degMultiple fiberPowerBound U_pos doubleCosetBound prasadRaw archFloor
    discBounds finiteClasses largePrimeZeroError smallPrimeBoundedExp productInvariants
    moritaOneColModel toricModuleRank twoPlaceFrobenius

/-- Closed-loop U3 direct Zarhin slice using `harvestedCommunityBundle`. -/
theorem harvested_u3_direct_zarhin_slice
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
  harvest_u3_direct_zarhin_slice harvestedCommunityBundle pointwiseGeM degMultiple
    fiberPowerBound hSlice hg hd hN₁ hN₂ hneq hgt₁ hgt₂

end
end AllGMerel.Community
