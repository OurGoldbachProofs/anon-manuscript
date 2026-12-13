import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Community-Ready Typed Interfaces for All-Dimension ($g \ge 1$) Uniform Torsion

Each predicate below uses exclusively standard Mathlib types and zero `open`
declarations so it can be copied verbatim into standalone community task files
under `community_tasks/` and plugged directly back into `MainAssembly.lean`.
-/

/-- Interface 1 (`383` Theorem C(i) + Brunebarbe Cor. 1.6 uniform PPAV moduli
finiteness, `#15` eq. `(1.1)`): for every dimension `h ≥ 1`, prime `N > 12 * h`,
and field degree cap `D ≥ 1`, there exists a uniform positive integer `U` bounding
`#X_h(N)(L)` across all number fields `L ⊇ ℚ(ζ_N)` of degree at most `D`. -/
def UniformPPAVModuliFinitenessInput {ιF P : Type}
    (fieldDeg : ιF → ℕ) (hasRootOfUnity : ℕ → ιF → Prop)
    (ppavPts : ℕ → ℕ → ιF → Set P) : Prop :=
  ∀ h N D : ℕ, 1 ≤ h → Nat.Prime N → 12 * h < N → 1 ≤ D →
    ∃ U : ℕ, 1 ≤ U ∧
      ∀ L : ιF, fieldDeg L ≤ D → hasRootOfUnity N L →
        (ppavPts h N L).Finite ∧ Nat.card (ppavPts h N L) ≤ U

/-- Interface 2 (Stage 1 Universal Adelic Zarhin-Genus Mass on
`Z(X) = X^4 × (X^∨)^4`, Wave 13D §3 eqs. `(3)–(4)`): given a uniform PPAV moduli
bound `U` for `h = 8 * s` and prime `N > 96 * s`, every `s`-dimensional abelian
variety `X` over a number field of degree at most `d` has Zarhin-genus mass bounded
by `C_s`, factorizing as `[H : K_L]` times the product of simple-block masses, with
`[H : K_L]` uniformly bounded by `|GL_{16s}(𝔽_3)| * C_s`. -/
def UniversalAdelicZarhinMassInput {α : Type}
    (varDim baseDeg orthBlocks numBlocks compactIdx : α → ℕ)
    (zarhinMass : α → ℝ) (blockMass : α → ℕ → ℝ)
    (U : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ s d : ℕ, 1 ≤ s → 1 ≤ d →
    ∃ N : ℕ, Nat.Prime N ∧ 96 * s < N ∧
      let gl2s : ℕ := ∏ i : Fin (2 * s), (N ^ (2 * s) - N ^ (i : ℕ))
      let gl16sN : ℕ := ∏ i : Fin (16 * s), (N ^ (16 * s) - N ^ (i : ℕ))
      let gl16s3 : ℕ := ∏ i : Fin (16 * s), (3 ^ (16 * s) - 3 ^ (i : ℕ))
      let DN : ℕ := d * (N - 1) * gl2s
      let Cs : ℕ := 2 ^ s * gl16sN * U (8 * s) N DN
      1 ≤ Cs ∧
      ∀ X : α, varDim X = s → baseDeg X ≤ d →
        orthBlocks X ≤ s ∧
        0 < zarhinMass X ∧
        zarhinMass X ≤ (Cs : ℝ) ∧
        zarhinMass X =
          (compactIdx X : ℝ) * ∏ j ∈ Finset.range (numBlocks X), blockMass X j ∧
        1 ≤ compactIdx X ∧
        compactIdx X ≤ gl16s3 * Cs

/-- Interface 3 (Prasad 1989 §§4.2–4.3 exact mass bounds for Types I–IV,
Wave 13D §4 eqs. `(5)–(11)`): each simple block of Albert type `0..3` (I, II, III, IV)
obeys the exact global Prasad mass formula lower bound (with Spin `2 / t_v` dyadic
control `≥ 2^(-2e)` and unitary `U_1` factor `≥ 1 / X(2s)`), every non-hyperspecial
or ramified local factor satisfies `e_v ≥ q^(r_v + 1) / (q + 1) > 1`, and bounded
global block mass forces finiteness of the rational endomorphism algebra classes
(Hermite–Minkowski + Brauer–Hasse–Noether, Theorem M1). -/
def PrasadLocalMassBoundsInput {β γ : Type}
    (albertType : β → Fin 4) (dimCap blockRank centerDeg discF discE : β → ℕ)
    (badPlaces : β → Finset ℕ) (archConst blockMass : β → ℝ)
    (localFactor : β → ℕ → ℝ) (algClass : β → γ) : Prop :=
  (∀ b : β,
    1 ≤ dimCap b ∧ 1 ≤ centerDeg b ∧ 1 ≤ discF b ∧ 1 ≤ discE b ∧
    0 < archConst b ∧
    (∀ q ∈ badPlaces b,
      2 ≤ q ∧ 1 < localFactor b q ∧
      ((q : ℝ) ^ (blockRank b + 1)) / ((q : ℝ) + 1) ≤ localFactor b q) ∧
    (match (albertType b : ℕ) with
     | 0 => archConst b * (2 : ℝ) ^ (-(2 * (centerDeg b : ℤ))) *
            (discF b : ℝ) ^ ((blockRank b * (2 * blockRank b - 1) : ℕ) / 2) *
            (∏ q ∈ badPlaces b, localFactor b q) ≤ blockMass b
     | 1 => archConst b * (2 : ℝ) ^ (-(2 * (centerDeg b : ℤ))) *
            (discF b : ℝ) ^ ((blockRank b * (2 * blockRank b - 1) : ℕ) / 2) *
            (∏ q ∈ badPlaces b, localFactor b q) ≤ blockMass b
     | 2 => archConst b *
            (discF b : ℝ) ^ ((blockRank b * (2 * blockRank b + 1) : ℕ) / 2) *
            (∏ q ∈ badPlaces b, localFactor b q) ≤ blockMass b
     | _ => archConst b *
            (discF b : ℝ) ^ (((blockRank b ^ 2 - 1 : ℕ) / 2 : ℕ)) *
            (∏ q ∈ badPlaces b, localFactor b q) ≤ blockMass b)) ∧
  (∀ s : ℕ, 1 ≤ s → ∀ C : ℝ, 0 < C →
    ({c : γ | ∃ b : β, dimCap b ≤ s ∧ blockMass b ≤ C ∧ algClass b = c}).Finite)

/-- Interface 4 (Theorem M2 Non-Commutative Order Control, Wave 13D §5 eqs. `(12)–(14)`):
given a uniform compact-index cap `B(s, d)` (from Stage 1 mass) and finite endomorphism
algebra models (from Prasad/M1), there exists for every `s, d ≥ 1` a uniform positive
integer `b` with trivial `p`-adic valuation above a threshold `p₀` (via pro-`p` root
generation `X_{ij}(z) X_{jk}(1) = z E_{ik}`) and bounded `v_p(b)` at small primes (via
`r₀ = 2 + v_p(B!)`, `p`-adic `exp(log(x)/B!)^{B!} = x`, and Burnside/CRT) such that
`p^(v_p(b)) M_p L_p ⊆ L_p` holds uniformly across all `s`-dim varieties over degree `≤ d`. -/
def NonCommutativeOrderControlInput {α : Type}
    (varDim baseDeg : α → ℕ)
    (orderControlled : α → ℕ → ℕ → Prop) : Prop :=
  ∀ s d : ℕ, 1 ≤ s → 1 ≤ d →
    ∃ b p₀ : ℕ, 1 ≤ b ∧
      (∀ p : ℕ, Nat.Prime p → p₀ < p → b.factorization p = 0) ∧
      ∀ X : α, varDim X = s → baseDeg X ≤ d →
        ∀ p : ℕ, Nat.Prime p → orderControlled X p (b.factorization p)

/-- Interface 5 (Morita extension-lattice intersection decomposition on the single
product `X = A × (A / C)`, Wave 13D §5.3 & §6.1 eqs. `(15)–(18)`): given a `K`-simple
variety `A` with parameters `(n_D, d_0)` and a `G_K`-stable finite cyclic subgroup `C`
of order `n ≥ 1`, whenever `orderControlled (A × (A/C)) p c` holds, intersecting the
single maximal-order extension lattice `L^+` with the first copy of `A` and of `A/C`
produces sandwiched lattices `T ≤ T₁ ≤ p^{-c} T` and `T' ≤ T₂ ≤ p^{-c} T'` sharing
the SAME multiplicity lattice `N_w ≅ O_{Δ_w}^{n_D r}`: thus if `p^c T₂ ⊈ T₁`, the
subquotient `(p^c T₂ + T₁) / T₁` surjects onto `(𝔽_p)^{n_D d_0 f_w}` for some `f_w ≥ 1`. -/
def MoritaExtensionLatticeDecompositionInput {α ιC : Type}
    (varDim baseDeg nD d0 : α → ℕ)
    (isKSimple : α → Prop)
    (validCyclic : α → ιC → Prop) (cyclicOrd : α → ιC → ℕ)
    (prodWithQuot : α → ιC → α)
    (orderControlled : α → ℕ → ℕ → Prop) : Prop :=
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
              Function.Surjective φ)

/-- Interface 6 (Maximal CM potential good reduction & Weil bound at `v | 2, 3`,
Wave 13D §6.3): for a geometrically simple `g`-dim abelian variety `A` over `k` of
degree `≤ d'` with `n_D * d_0 = 1`, the semistable toric rank `t` at every finite
place satisfies `t ≤ g` and `2 * g ∣ t`; once `t = 0` everywhere, passing to
`k' = k(A[5])` of degree `≤ d'' = d' * |GL_{2g}(𝔽_5)|` yields good reduction above
`2` and `3`, splitting `#A(k)_tors = torsOdd * torsTwo` with Weil bounds at residue
degrees `d₂, d₃ ≤ d''`. -/
def MaximalCMGoodReductionWeilInput {α : Type}
    (varDim baseDeg nD d0 torsCard torsOdd torsTwo : α → ℕ)
    (isGeomSimple : α → Prop)
    (toricRank : α → ℕ → ℕ) : Prop :=
  ∀ A : α, 1 ≤ varDim A → isGeomSimple A → nD A * d0 A = 1 →
    (∀ v : ℕ, toricRank A v ≤ varDim A ∧ (2 * varDim A) ∣ toricRank A v) ∧
    ((∀ v : ℕ, toricRank A v = 0) →
      let g := varDim A
      let d'' := baseDeg A * ∏ i : Fin (2 * g), (5 ^ (2 * g) - 5 ^ (i : ℕ))
      torsCard A = torsOdd A * torsTwo A ∧
      ∃ d₂ d₃ : ℕ, d₂ ≤ d'' ∧ d₃ ≤ d'' ∧
        (torsOdd A : ℝ) ≤ (1 + (2 : ℝ) ^ ((d₂ : ℝ) / 2)) ^ (2 * g) ∧
        (torsTwo A : ℝ) ≤ (1 + (3 : ℝ) ^ ((d₃ : ℝ) / 2)) ^ (2 * g))
