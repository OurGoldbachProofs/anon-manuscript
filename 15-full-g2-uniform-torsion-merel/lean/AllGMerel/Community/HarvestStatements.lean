import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Exact harvested statement definitions for the 6 completed community tasks
(`L-erdos-ms15-*`) for the all-dimension uniform torsion formalization
(`AllGMerel`).

Each `Prop` definition below is character-for-character identical to the
corresponding harvested theorem in `AllGMerel.Community.Harvested.*`
(`import Mathlib` / Mathlib submodules only, zero `open`).
-/

namespace AllGMerel.Community

noncomputable section

/-- Task 01 (`L-erdos-ms15-baily-borel-cyclotomic-strata-and-zarhin-slice`):
Unimodular Zarhin block-shear determinant over arbitrary commutative rings, two-prime
Sylow level avoidance into `lcm(1, ..., M₀)`, and cyclotomic degree-stratum reduction
to `UniformPPAVModuliFinitenessInput`. -/
def CommunityBailyBorelCyclotomicStrataAndZarhinSliceStmt : Prop :=
  (∀ (R : Type) [CommRing R] (n : ℕ) (m : R) (B C : Matrix (Fin n) (Fin n) R),
    C * B = (m - 1) • (1 : Matrix (Fin n) (Fin n) R) →
    let Q : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
      Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) R) B C (m • (1 : Matrix (Fin n) (Fin n) R))
    let U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
      Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) R) (-B) 0 (1 : Matrix (Fin n) (Fin n) R)
    let L : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
      Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) R) 0 (-C) (1 : Matrix (Fin n) (Fin n) R)
    L * Q * U = 1 ∧ Matrix.det U = 1 ∧ Matrix.det L = 1 ∧ Matrix.det Q = 1) ∧
  (∀ (n M0 N1 N2 : ℕ),
    1 ≤ n → 1 ≤ M0 → N1 ≠ N2 →
    (∀ p : ℕ, Nat.Prime p → p ≠ N1 → p ^ (n.factorization p) ≤ M0) →
    (∀ p : ℕ, Nat.Prime p → p ≠ N2 → p ^ (n.factorization p) ≤ M0) →
    1 ≤ (Finset.Icc 1 M0).lcm id ∧
    n ∣ (Finset.Icc 1 M0).lcm id ∧
    n ≤ (Finset.Icc 1 M0).lcm id) ∧
  (∀ (ιF P : Type) (fieldDeg : ιF → ℕ) (hasRootOfUnity : ℕ → ιF → Prop)
     (ppavPts : ℕ → ℕ → ιF → Set P),
    (∀ h N : ℕ, 1 ≤ h → Nat.Prime N → 12 * h < N →
      ∀ L : ιF, hasRootOfUnity N L → (ppavPts h N L).Finite) →
    (∀ N : ℕ, Nat.Prime N → ∀ L : ιF,
      hasRootOfUnity N L → ∃ e : ℕ, 1 ≤ e ∧ fieldDeg L = e * (N - 1)) →
    (∀ h N e : ℕ, 1 ≤ h → Nat.Prime N → 12 * h < N → 1 ≤ e →
      ∃ U_e : ℕ, ∀ L : ιF, fieldDeg L = e * (N - 1) → hasRootOfUnity N L →
        Nat.card (ppavPts h N L) ≤ U_e) →
    ∀ h N D : ℕ, 1 ≤ h → Nat.Prime N → 12 * h < N → 1 ≤ D →
      ∃ U : ℕ, 1 ≤ U ∧
        ∀ L : ιF, fieldDeg L ≤ D → hasRootOfUnity N L →
          (ppavPts h N L).Finite ∧ Nat.card (ppavPts h N L) ≤ U)

/-- Task 02 (`L-erdos-ms15-gl-fq-cardinality-adelic-coset-index-and-zarhin-mass`):
Exact cardinality of `GL_m(𝔽_p)`, weighted double-coset mass vs. enlarged open-compact
subgroup orbit index, and level-`N > 96s` reduction to `UniversalAdelicZarhinMassInput`. -/
def CommunityGlFqCardinalityAdelicCosetIndexAndZarhinMassStmt : Prop :=
  (∀ (m p : ℕ),
    1 ≤ m → Nat.Prime p →
    Nat.card (Matrix.GeneralLinearGroup (Fin m) (ZMod p)) =
      (Finset.univ : Finset (Fin m)).prod (fun i => p ^ m - p ^ (i : ℕ))) ∧
  (∀ (I : Finset ℕ) (stabK orbitCard : ℕ → ℕ) (M_aut C_s : ℕ),
    I.Nonempty → I.card ≤ C_s → 1 ≤ M_aut →
    (∀ u ∈ I, 1 ≤ stabK u ∧ 1 ≤ orbitCard u ∧ orbitCard u ≤ M_aut) →
    0 < I.sum (fun u => (1 : ℝ) / (stabK u : ℝ)) ∧
    I.sum (fun u => (1 : ℝ) / (stabK u : ℝ)) ≤ (C_s : ℝ) ∧
    1 ≤ I.sum orbitCard ∧
    I.sum orbitCard ≤ M_aut * C_s) ∧
  (∀ (α : Type) (varDim baseDeg orthBlocks numBlocks compactIdx : α → ℕ)
     (zarhinMass : α → ℝ) (blockMass : α → ℕ → ℝ) (U : ℕ → ℕ → ℕ → ℕ),
    (∀ h N D : ℕ, 1 ≤ h → Nat.Prime N → 12 * h < N → 1 ≤ D → 1 ≤ U h N D) →
    (∀ s d N : ℕ, 1 ≤ s → 1 ≤ d → Nat.Prime N → 96 * s < N →
      let gl2s : ℕ := (Finset.univ : Finset (Fin (2 * s))).prod (fun i => N ^ (2 * s) - N ^ (i : ℕ))
      let gl16sN : ℕ := (Finset.univ : Finset (Fin (16 * s))).prod (fun i => N ^ (16 * s) - N ^ (i : ℕ))
      let gl16s3 : ℕ := (Finset.univ : Finset (Fin (16 * s))).prod (fun i => 3 ^ (16 * s) - 3 ^ (i : ℕ))
      let DN : ℕ := d * (N - 1) * gl2s
      let Cs : ℕ := 2 ^ s * gl16sN * U (8 * s) N DN
      ∀ X : α, varDim X = s → baseDeg X ≤ d →
        orthBlocks X ≤ s ∧ 0 < zarhinMass X ∧ zarhinMass X ≤ (Cs : ℝ) ∧
        zarhinMass X =
          (compactIdx X : ℝ) * (Finset.range (numBlocks X)).prod (fun j => blockMass X j) ∧
        1 ≤ compactIdx X ∧ compactIdx X ≤ gl16s3 * Cs) →
    ∀ s d : ℕ, 1 ≤ s → 1 ≤ d →
      ∃ N : ℕ, Nat.Prime N ∧ 96 * s < N ∧
        let gl2s : ℕ := (Finset.univ : Finset (Fin (2 * s))).prod (fun i => N ^ (2 * s) - N ^ (i : ℕ))
        let gl16sN : ℕ := (Finset.univ : Finset (Fin (16 * s))).prod (fun i => N ^ (16 * s) - N ^ (i : ℕ))
        let gl16s3 : ℕ := (Finset.univ : Finset (Fin (16 * s))).prod (fun i => 3 ^ (16 * s) - 3 ^ (i : ℕ))
        let DN : ℕ := d * (N - 1) * gl2s
        let Cs : ℕ := 2 ^ s * gl16sN * U (8 * s) N DN
        1 ≤ Cs ∧
        ∀ X : α, varDim X = s → baseDeg X ≤ d →
          orthBlocks X ≤ s ∧
          0 < zarhinMass X ∧
          zarhinMass X ≤ (Cs : ℝ) ∧
          zarhinMass X =
            (compactIdx X : ℝ) * (Finset.range (numBlocks X)).prod (fun j => blockMass X j) ∧
          1 ≤ compactIdx X ∧
          compactIdx X ≤ gl16s3 * Cs)

/-- Task 03 (`L-erdos-ms15-prasad-parahoric-mass-exponents-and-m1-finiteness`):
Prasad (1989) hyperspecial vs. non-hyperspecial orthogonal volume ratio and Type III
`q^{32}` vs. `q^{36}` sharpness, finite ramified-prime & discriminant extraction from
global mass products, and reduction to `PrasadLocalMassBoundsInput`. -/
def CommunityPrasadParahoricMassExponentsAndM1FinitenessStmt : Prop :=
  (∀ (r : ℕ) (q : ℝ),
    4 ≤ r → 2 ≤ q →
    let rhoSO : ℝ :=
      (1 - q ^ (-(r : ℤ))) *
        (Finset.Icc 1 (r - 1)).prod (fun k => 1 - q ^ (-(2 * (k : ℤ))))
    let rhoSp4 : ℝ :=
      (Finset.Icc 1 4).prod (fun k => 1 - (q ^ 2) ^ (-(2 * (k : ℤ))))
    1 / 2 < rhoSO ∧
    (rhoSO)⁻¹ < 2 ∧
    2 * (rhoSO)⁻¹ < q ^ (r + 1) / (q + 1) ∧
    1 / 2 ≤ rhoSp4 ∧
    (q ^ 32 / rhoSp4) / q ^ 36 ≤ 2 / q ^ 4) ∧
  (∀ (e r D_F : ℕ) (S : Finset ℕ) (loc : ℕ → ℝ) (c0 C : ℝ),
    1 ≤ e → 1 ≤ r → 1 ≤ D_F → 0 < c0 → 0 < C →
    (∀ q ∈ S, 2 ≤ q ∧ ((q : ℝ) ^ (r + 1)) / ((q : ℝ) + 1) ≤ loc q) →
    c0 * (2 : ℝ) ^ (-(2 * (e : ℤ))) * (D_F : ℝ) ^ r * S.prod loc ≤ C →
    let M_bound : ℝ := C * (2 : ℝ) ^ (2 * (e : ℤ)) / c0
    (D_F : ℝ) ≤ M_bound ∧ ∀ q ∈ S, (q : ℝ) ≤ 2 * M_bound) ∧
  (∀ (β γ : Type) (albertType : β → Fin 4)
     (dimCap blockRank centerDeg discF discE : β → ℕ)
     (badPlaces : β → Finset ℕ) (archConst blockMass : β → ℝ)
     (localFactor : β → ℕ → ℝ) (algClass : β → γ),
    (∀ b : β,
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
              (badPlaces b).prod (fun q => localFactor b q) ≤ blockMass b)) →
    (∀ s : ℕ, 1 ≤ s → ∃ a_min : ℝ, 0 < a_min ∧ ∀ b : β, dimCap b ≤ s → a_min ≤ archConst b) →
    (∀ s : ℕ, 1 ≤ s → ∀ C : ℝ, 0 < C →
      ∃ D_max : ℕ, ∀ b : β, dimCap b ≤ s → blockMass b ≤ C →
        discF b ≤ D_max ∧ discE b ≤ D_max) →
    (∀ s D_max Q_max : ℕ,
      ({c : γ | ∃ b : β, dimCap b ≤ s ∧ discF b ≤ D_max ∧ discE b ≤ D_max ∧
        badPlaces b ⊆ Finset.Icc 2 Q_max ∧ algClass b = c}).Finite) →
    (∀ b : β,
      1 ≤ dimCap b ∧ 1 ≤ centerDeg b ∧ 1 ≤ discF b ∧ 1 ≤ discE b ∧
      0 < archConst b ∧
      (∀ q ∈ badPlaces b,
        2 ≤ q ∧ 1 < localFactor b q ∧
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
              (badPlaces b).prod (fun q => localFactor b q) ≤ blockMass b)) ∧
    (∀ s : ℕ, 1 ≤ s → ∀ C : ℝ, 0 < C →
      ({c : γ | ∃ b : β, dimCap b ≤ s ∧ blockMass b ≤ C ∧ algClass b = c}).Finite))

/-- Task 04 (`L-erdos-ms15-hyperbolic-root-generation-adjugate-span-and-m2-order`):
Hyperbolic root-element product `X_{ij}(z) X_{jk}(1) = z E_{ik}` and skew-adjointness,
adjugate determinant lattice span `det(D) • v`, and finite-prime product factorization
assembly to `NonCommutativeOrderControlInput`. -/
def CommunityHyperbolicRootGenerationAdjugateSpanAndM2OrderStmt : Prop :=
  (∀ (R : Type) [CommRing R] (l : ℕ) (i j k : Fin (2 * l)) (z z_star eps : R),
    let eMat : Fin (2 * l) → Fin (2 * l) → R → Matrix (Fin (2 * l)) (Fin (2 * l)) R :=
      fun a b u r c => if r = a ∧ c = b then u else 0
    let rootMat : Fin (2 * l) → Fin (2 * l) → R → R → Matrix (Fin (2 * l)) (Fin (2 * l)) R :=
      fun a b u v => eMat a b u - eMat (Fin.rev b) (Fin.rev a) v
    let J_hyp : Matrix (Fin (2 * l)) (Fin (2 * l)) R :=
      fun r c => if r = Fin.rev c then 1 else 0
    i ≠ j → i ≠ Fin.rev j → j ≠ Fin.rev k → i ≠ k →
    rootMat i j z z_star * rootMat j k 1 eps = eMat i k z ∧
    Matrix.transpose (rootMat i j z z) * J_hyp + J_hyp * rootMat i j z z = 0) ∧
  (∀ (m : ℕ) (D : Matrix (Fin m) (Fin m) ℤ) (v : Fin m → ℤ),
    ∃ coeff : Fin m → ℤ,
      (Finset.univ : Finset (Fin m)).sum (fun col => coeff col • (fun row => D row col)) =
        Matrix.det D • v) ∧
  (∀ (α : Type) (varDim baseDeg : α → ℕ) (orderControlled : α → ℕ → ℕ → Prop),
    (∀ s d : ℕ, 1 ≤ s → 1 ≤ d →
      ∃ p₀ : ℕ, ∀ X : α, varDim X = s → baseDeg X ≤ d →
        ∀ p : ℕ, Nat.Prime p → p₀ < p → orderControlled X p 0) →
    (∀ s d p₀ : ℕ, 1 ≤ s → 1 ≤ d →
      ∃ cFun : ℕ → ℕ, ∀ X : α, varDim X = s → baseDeg X ≤ d →
        ∀ p : ℕ, Nat.Prime p → p ≤ p₀ → orderControlled X p (cFun p)) →
    ∀ s d : ℕ, 1 ≤ s → 1 ≤ d →
      ∃ b p₀ : ℕ, 1 ≤ b ∧
        (∀ p : ℕ, Nat.Prime p → p₀ < p → b.factorization p = 0) ∧
        ∀ X : α, varDim X = s → baseDeg X ≤ d →
          ∀ p : ℕ, Nat.Prime p → orderControlled X p (b.factorization p))

/-- Task 05 (`L-erdos-ms15-morita-column-intersection-and-common-multiplicity-lattice`):
Common Morita Multiplicity Lattice forced vanishing & `e ≤ 2c` cyclic exponent
bound, together with multi-column `N_w ≅ O_{Δ_w}^{n_D r}` residue surjection lift to
`MoritaExtensionLatticeDecompositionInput`. -/
def CommunityMoritaColumnIntersectionAndCommonMultiplicityLatticeStmt : Prop :=
  (∀ (V : Type) [AddCommGroup V] (T T' T₁ T₂ : AddSubgroup V) (p c e m : ℕ),
    Nat.Prime p → 2 ≤ m →
    T ≤ T₁ →
    (∀ x ∈ T₁, (p ^ c) • x ∈ T) →
    T' ≤ T₂ →
    (∀ x ∈ T₂, (p ^ c) • x ∈ T') →
    IsAddCyclic (T' ⧸ T.comap T'.subtype) →
    Nat.card (T' ⧸ T.comap T'.subtype) = p ^ e →
    (¬ (∀ x ∈ T₂, (p ^ c) • x ∈ T₁) →
      ∃ f_w : ℕ, 1 ≤ f_w ∧
        ∃ φ : ↥(T₂.map (nsmulAddMonoidHom (p ^ c)) ⊔ T₁) ⧸
                T₁.comap (T₂.map (nsmulAddMonoidHom (p ^ c)) ⊔ T₁).subtype →+
              (Fin (m * f_w) → ZMod p),
          Function.Surjective φ) →
    (∀ x ∈ T₂, (p ^ c) • x ∈ T₁) ∧
    (∀ x ∈ T', (p ^ (2 * c)) • x ∈ T) ∧
    e ≤ 2 * c) ∧
  (∀ (α ιC : Type) (varDim baseDeg nD d0 : α → ℕ) (isKSimple : α → Prop)
     (validCyclic : α → ιC → Prop) (cyclicOrd : α → ιC → ℕ)
     (prodWithQuot : α → ιC → α) (orderControlled : α → ℕ → ℕ → Prop),
    (∀ A : α, ∀ C : ιC, isKSimple A → validCyclic A C →
      varDim (prodWithQuot A C) = 2 * varDim A ∧
      baseDeg (prodWithQuot A C) ≤ baseDeg A ∧
      1 ≤ cyclicOrd A C) →
    (∀ A : α, ∀ C : ιC, isKSimple A → validCyclic A C →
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
                Function.Surjective ψ)) →
    ∀ A : α, ∀ C : ιC, isKSimple A → validCyclic A C →
      varDim (prodWithQuot A C) = 2 * varDim A ∧
      baseDeg (prodWithQuot A C) ≤ baseDeg A ∧
      1 ≤ cyclicOrd A C ∧
      ∀ p c : ℕ, Nat.Prime p → orderControlled (prodWithQuot A C) p c →
        ∃ (V : Type) (_ : AddCommGroup V) (T T' T₁ T₂ : AddSubgroup V),
          T ≤ T' ∧
          T ≤ T₁ ∧
          (∀ x ∈ T₁, (p ^ c) • x ∈ T) ∧
          T' ≤ T₂ ∧
          (∀ x ∈ T₂, (p ^ c) • x ∈ T') ∧
          IsAddCyclic (T' ⧸ T.comap T'.subtype) ∧
          Nat.card (T' ⧸ T.comap T'.subtype) = p ^ ((cyclicOrd A C).factorization p) ∧
          (¬ (∀ x ∈ T₂, (p ^ c) • x ∈ T₁) →
            ∃ f_w : ℕ, 1 ≤ f_w ∧
              ∃ φ : ↥(T₂.map (nsmulAddMonoidHom (p ^ c)) ⊔ T₁) ⧸
                      T₁.comap (T₂.map (nsmulAddMonoidHom (p ^ c)) ⊔ T₁).subtype →+
                    (Fin (nD A * d0 A * f_w) → ZMod p),
                Function.Surjective φ))

/-- Task 06 (`L-erdos-ms15-maximal-cm-good-reduction-weil-and-gaussian-cyclic`):
Minkowski principal-congruence matrix torsion-freeness (`N ≥ 3`), Gaussian-integer
`ℤ[i] / (2+i)^a ↠ ZMod (5^a)` unbounded cyclic witness, and Frobenius
Hasse–Weil product reduction to `MaximalCMGoodReductionWeilInput`. -/
def CommunityMaximalCMGoodReductionWeilAndGaussianCyclicStmt : Prop :=
  (∀ (n N k : ℕ) (A B : Matrix (Fin n) (Fin n) ℤ),
    3 ≤ N → 1 ≤ k → A = 1 + (N : ℤ) • B → A ^ k = 1 → A = 1) ∧
  (∀ (a : ℕ),
    1 ≤ a →
    let alpha5 : Zsqrtd (-1) := ⟨2, 1⟩
    ∃ φ : Zsqrtd (-1) →+* ZMod (5 ^ a),
      Function.Surjective φ ∧
      φ (alpha5 ^ a) = 0 ∧
      IsAddCyclic (ZMod (5 ^ a)) ∧
      Nat.card (ZMod (5 ^ a)) = 5 ^ a) ∧
  (∀ (α : Type) (varDim baseDeg nD d0 torsCard torsOdd torsTwo : α → ℕ)
     (isGeomSimple : α → Prop) (toricRank : α → ℕ → ℕ),
    (∀ A : α, 1 ≤ varDim A → isGeomSimple A → nD A * d0 A = 1 →
      ∀ v : ℕ, toricRank A v ≤ varDim A ∧ ∃ m_v : ℕ, toricRank A v = 2 * varDim A * m_v) →
    (∀ A : α, 1 ≤ varDim A → isGeomSimple A → nD A * d0 A = 1 →
      (∀ v : ℕ, toricRank A v = 0) →
      let g := varDim A
      let d'' := baseDeg A * (Finset.univ : Finset (Fin (2 * g))).prod (fun i => 5 ^ (2 * g) - 5 ^ (i : ℕ))
      torsCard A = torsOdd A * torsTwo A ∧
      ∃ (d₂ d₃ : ℕ) (eig₂ eig₃ : Fin (2 * g) → ℂ),
        d₂ ≤ d'' ∧ d₃ ≤ d'' ∧
        (∀ j : Fin (2 * g), ‖eig₂ j‖ = (2 : ℝ) ^ ((d₂ : ℝ) / 2)) ∧
        (∀ j : Fin (2 * g), ‖eig₃ j‖ = (3 : ℝ) ^ ((d₃ : ℝ) / 2)) ∧
        (torsOdd A : ℝ) ≤ ‖(Finset.univ : Finset (Fin (2 * g))).prod (fun j => (1 : ℂ) - eig₂ j)‖ ∧
        (torsTwo A : ℝ) ≤ ‖(Finset.univ : Finset (Fin (2 * g))).prod (fun j => (1 : ℂ) - eig₃ j)‖) →
    ∀ A : α, 1 ≤ varDim A → isGeomSimple A → nD A * d0 A = 1 →
      (∀ v : ℕ, toricRank A v ≤ varDim A ∧ (2 * varDim A) ∣ toricRank A v) ∧
      ((∀ v : ℕ, toricRank A v = 0) →
        let g := varDim A
        let d'' := baseDeg A * (Finset.univ : Finset (Fin (2 * g))).prod (fun i => 5 ^ (2 * g) - 5 ^ (i : ℕ))
        torsCard A = torsOdd A * torsTwo A ∧
        ∃ d₂ d₃ : ℕ, d₂ ≤ d'' ∧ d₃ ≤ d'' ∧
          (torsOdd A : ℝ) ≤ (1 + (2 : ℝ) ^ ((d₂ : ℝ) / 2)) ^ (2 * g) ∧
          (torsTwo A : ℝ) ≤ (1 + (3 : ℝ) ^ ((d₃ : ℝ) / 2)) ^ (2 * g)))

abbrev Task01Stmt : Prop := CommunityBailyBorelCyclotomicStrataAndZarhinSliceStmt
abbrev Task02Stmt : Prop := CommunityGlFqCardinalityAdelicCosetIndexAndZarhinMassStmt
abbrev Task03Stmt : Prop := CommunityPrasadParahoricMassExponentsAndM1FinitenessStmt
abbrev Task04Stmt : Prop := CommunityHyperbolicRootGenerationAdjugateSpanAndM2OrderStmt
abbrev Task05Stmt : Prop := CommunityMoritaColumnIntersectionAndCommonMultiplicityLatticeStmt
abbrev Task06Stmt : Prop := CommunityMaximalCMGoodReductionWeilAndGaussianCyclicStmt

end
end AllGMerel.Community
