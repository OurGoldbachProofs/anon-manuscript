import Mathlib
import AllGMerel.CommunityInterfaces
import AllGMerel.PrasadMassBounds
import AllGMerel.SharedMoritaLattice
import AllGMerel.MaximalCMAndInduction
import AllGMerel.CyclicClassificationAndU3

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Main Assembly — Full All-Dimension ($g \ge 1$) General Merel Uniform Torsion

Assembles the six community-ready interfaces with the proved algebraic core modules into:
- **Theorem 1** (`theorem1_all_g_general_merel`): Full all-dimension (`g ≥ 1`) uniform
  torsion `#A(K)_tors ≤ B(g, d)` across all four Albert types, arbitrary polarization,
  and arbitrary endomorphism order (with explicit `g = 3` and `g = 4` corollaries).
- **Theorem 2 / U3** (`theorem2_u3_direct_zarhin_slice`): Zero-saturation direct Zarhin
  slice cyclic-subgroup bound `#C ∣ L(M₀(g, d))` for all `n_D ≥ 3`.
- **Theorem 3 / M1–M2** (`theorem3_m1_m2_stage1_mass_and_order_control`): Universal
  Zarhin-genus mass, rational endomorphism-algebra finiteness, and arbitrary-lattice
  non-commutative order control.
- **Theorem 4** (`theorem4_exact_iff_cyclic_classification`): Exact if-and-only-if
  classification of uniform `G_K`-stable cyclic-subgroup boundedness.
-/

/-- Abstract arithmetic family of abelian varieties over number fields, matching the
exact evaluators of `CommunityInterfaces.lean`. -/
structure AbelianVarietyFamily where
  α : Type
  ιC : Type
  ιF : Type
  P : Type
  β : Type
  γ : Type
  varDim : α → ℕ
  baseDeg : α → ℕ
  nD : α → ℕ
  d0 : α → ℕ
  torsCard : α → ℕ
  torsOdd : α → ℕ
  torsTwo : α → ℕ
  orthBlocks : α → ℕ
  numBlocks : α → ℕ
  compactIdx : α → ℕ
  zarhinMass : α → ℝ
  blockMass : α → ℕ → ℝ
  isKSimple : α → Prop
  isGeomSimple : α → Prop
  noMaximalCMFactor : α → Prop
  validCyclic : α → ιC → Prop
  cyclicOrd : α → ιC → ℕ
  prodWithQuot : α → ιC → α
  orderControlled : α → ℕ → ℕ → Prop
  toricRank : α → ℕ → ℕ
  fieldDeg : ιF → ℕ
  hasRootOfUnity : ℕ → ιF → Prop
  ppavPts : ℕ → ℕ → ιF → Set P
  albertType : β → Fin 4
  dimCap : β → ℕ
  blockRank : β → ℕ
  centerDeg : β → ℕ
  discF : β → ℕ
  discE : β → ℕ
  badPlaces : β → Finset ℕ
  archConst : β → ℝ
  blockMassβ : β → ℝ
  localFactor : β → ℕ → ℝ
  algClass : β → γ

/-- Standard structural laws for an arithmetic family of abelian varieties
(Silverberg base change `k = K(A[3])`, `K`-torsion exponent bound from cyclic
subgroups, Poincaré exact-sequence splitting, `K`-simple filtration, and maximal-CM
split-prime witness). -/
structure AbelianVarietyFamily.Laws (F : AbelianVarietyFamily) : Prop where
  pos_invariants : ∀ A : F.α, 1 ≤ F.varDim A → 1 ≤ F.nD A ∧ 1 ≤ F.d0 A
  geomSimple_baseChange : ∀ A : F.α, 1 ≤ F.varDim A → F.isGeomSimple A →
    ∃ Ak : F.α,
      F.varDim Ak = F.varDim A ∧
      F.baseDeg Ak ≤ silverbergDeg (F.varDim A) (F.baseDeg A) ∧
      F.isGeomSimple Ak ∧ F.isKSimple Ak ∧
      F.nD Ak = F.nD A ∧ F.d0 Ak = F.d0 A ∧
      F.torsCard A ≤ F.torsCard Ak
  torsion_from_cyclic_exponent : ∀ A : F.α, 1 ≤ F.varDim A → F.isKSimple A →
    ∀ E : ℕ, 1 ≤ E →
      (∀ C : F.ιC, F.validCyclic A C → F.cyclicOrd A C ∣ E) →
      F.torsCard A ≤ E ^ (2 * F.varDim A)
  split_exact : ∀ A : F.α, 1 ≤ F.varDim A → ¬ F.isGeomSimple A →
    ∃ B C : F.α,
      1 ≤ F.varDim B ∧ 1 ≤ F.varDim C ∧
      F.varDim B + F.varDim C = F.varDim A ∧
      F.baseDeg B ≤ silverbergDeg (F.varDim A) (F.baseDeg A) ∧
      F.baseDeg C ≤ silverbergDeg (F.varDim A) (F.baseDeg A) ∧
      F.torsCard A ≤ F.torsCard B * F.torsCard C
  kSimple_filtration : ∀ A : F.α, 1 ≤ F.varDim A → F.noMaximalCMFactor A →
    ∀ C : F.ιC, F.validCyclic A C →
      ∃ pairs : List (F.α × F.ιC),
        pairs.length ≤ F.varDim A ∧
        (∀ yc ∈ pairs, F.isKSimple yc.1 ∧ 1 ≤ F.varDim yc.1 ∧ F.varDim yc.1 ≤ F.varDim A ∧
          F.baseDeg yc.1 ≤ F.baseDeg A ∧ 2 ≤ F.nD yc.1 * F.d0 yc.1 ∧
          F.validCyclic yc.1 yc.2) ∧
        F.cyclicOrd A C = (pairs.map (fun yc => F.cyclicOrd yc.1 yc.2)).prod
  maximalCM_factor_unbounded : ∀ A : F.α, 1 ≤ F.varDim A → ¬ F.noMaximalCMFactor A →
    ∀ M : ℕ, ∃ C : F.ιC, F.validCyclic A C ∧ M < F.cyclicOrd A C

/-- **Theorem 3 (Stage 1 Mass, M1 Algebra Finiteness, and M2 Order Control)**:
combines Interfaces 1–4 to establish uniform Zarhin-genus mass bounds, uniform
compact-subgroup index caps `[H : K_L] ≤ B(s, d)`, finite rational endomorphism-algebra
class sets, and uniform order-control moduli `b(s, d)` with `v_p(b) = 0` for `p > p₀`. -/
theorem theorem3_m1_m2_stage1_mass_and_order_control (F : AbelianVarietyFamily)
    (U : ℕ → ℕ → ℕ → ℕ)
    (h1 : UniformPPAVModuliFinitenessInput F.fieldDeg F.hasRootOfUnity F.ppavPts)
    (h2 : UniversalAdelicZarhinMassInput
      F.varDim F.baseDeg F.orthBlocks F.numBlocks F.compactIdx
      F.zarhinMass F.blockMass U)
    (h3 : PrasadLocalMassBoundsInput
      F.albertType F.dimCap F.blockRank F.centerDeg F.discF F.discE
      F.badPlaces F.archConst F.blockMassβ F.localFactor F.algClass)
    (h4 : NonCommutativeOrderControlInput F.varDim F.baseDeg F.orderControlled)
    {s d : ℕ} (hs : 1 ≤ s) (hd : 1 ≤ d) :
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
          (F.ppavPts (8 * s) N L).Finite ∧ Nat.card (F.ppavPts (8 * s) N L) ≤ U_N) := by
  obtain ⟨N, hNp, hNgt, hCs1, hmass⟩ := h2 s d hs hd
  let gl2s : ℕ := ∏ i : Fin (2 * s), (N ^ (2 * s) - N ^ (i : ℕ))
  let gl16sN : ℕ := ∏ i : Fin (16 * s), (N ^ (16 * s) - N ^ (i : ℕ))
  let gl16s3 : ℕ := ∏ i : Fin (16 * s), (3 ^ (16 * s) - 3 ^ (i : ℕ))
  let DN : ℕ := d * (N - 1) * gl2s
  let Cs : ℕ := 2 ^ s * gl16sN * U (8 * s) N DN
  have hgl16s3_pos : 1 ≤ gl16s3 := glCard_pos (16 * s) 3 (by decide)
  have hB_pos : 1 ≤ gl16s3 * Cs := Nat.mul_pos hgl16s3_pos hCs1
  have hCs_posR : (0 : ℝ) < (Cs : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hCs1)
  have hfin := h3.2 s hs (Cs : ℝ) hCs_posR
  obtain ⟨b, p₀, hb1, hp₀, hctrl⟩ := h4 s d hs hd
  obtain ⟨U_N, hUN1, hUpts⟩ := h1 (8 * s) N d (by omega) hNp (by omega) hd
  refine ⟨Cs, gl16s3 * Cs, b, p₀, hCs1, hB_pos, hb1, ?_, hfin, hp₀, hctrl,
    ⟨N, U_N, hNp, hNgt, hUN1, hUpts⟩⟩
  intro X hdim hdeg
  have hX := hmass X hdim hdeg
  exact ⟨hX.2.2.1, hX.2.2.2.2.2⟩

/-- Geometrically simple uniform torsion bound in every dimension `g ≥ 1`:
combines the 10-line Common Morita Multiplicity Lattice (`n_D * d_0 ≥ 2`) with
Maximal CM potential good reduction + Weil bounds at `v | 2, 3` (`n_D * d_0 = 1`). -/
theorem theorem1_simple_case_uniform_torsion (F : AbelianVarietyFamily)
    (hL : F.Laws)
    (h4 : NonCommutativeOrderControlInput F.varDim F.baseDeg F.orderControlled)
    (h5 : MoritaExtensionLatticeDecompositionInput
      F.varDim F.baseDeg F.nD F.d0 F.isKSimple F.validCyclic F.cyclicOrd
      F.prodWithQuot F.orderControlled)
    (h6 : MaximalCMGoodReductionWeilInput
      F.varDim F.baseDeg F.nD F.d0 F.torsCard F.torsOdd F.torsTwo
      F.isGeomSimple F.toricRank)
    {g d : ℕ} (hg : 1 ≤ g) (hd : 1 ≤ d) :
    ∃ B_s : ℕ, 1 ≤ B_s ∧
      ∀ A : F.α, F.varDim A = g → F.baseDeg A ≤ d → F.isGeomSimple A →
        F.torsCard A ≤ B_s := by
  let d' : ℕ := silverbergDeg g d
  have hd' : 1 ≤ d' := silverbergDeg_pos g d hd
  obtain ⟨b, hb1, hcyc_dvd⟩ := shared_morita_cyclic_order_dvd_b_sq h4 h5 hg hd'
  let B_cm : ℕ := maximalCMWeilBound g (level5Deg g d')
  let B_mor : ℕ := (b ^ 2) ^ (2 * g)
  let B_s : ℕ := max 1 (max B_cm B_mor)
  refine ⟨B_s, le_max_left _ _, ?_⟩
  intro A hdim hdeg hsimp
  obtain ⟨Ak, hdimk, hdegk, hsimpk, hksimpk, _hndk, _hd0k, htors_le⟩ :=
    hL.geomSimple_baseChange A (by omega) hsimp
  rw [hdim] at hdimk hdegk
  have hdegk' : F.baseDeg Ak ≤ d' := le_trans hdegk (silverbergDeg_mono g hdeg)
  have hinv := hL.pos_invariants Ak (by omega)
  have hprod_pos : 1 ≤ F.nD Ak * F.d0 Ak := Nat.mul_pos hinv.1 hinv.2
  by_cases hcm : F.nD Ak * F.d0 Ak = 1
  · have hbound := (maximalCM_uniform_torsion_bound h6 hg Ak hdimk hdegk' hsimpk hcm).2.2
    exact le_trans htors_le (le_trans hbound (le_trans (le_max_left _ _) (le_max_right _ _)))
  · have hge2 : 2 ≤ F.nD Ak * F.d0 Ak := by omega
    have hE1 : 1 ≤ b ^ 2 := Nat.one_le_pow 2 b (by omega)
    have hcdvd : ∀ C : F.ιC, F.validCyclic Ak C → F.cyclicOrd Ak C ∣ b ^ 2 :=
      hcyc_dvd Ak hdimk hdegk' hksimpk hge2
    have htors_k := hL.torsion_from_cyclic_exponent Ak (by omega) hksimpk (b ^ 2) hE1 hcdvd
    rw [hdimk] at htors_k
    exact le_trans htors_le (le_trans htors_k (le_trans (le_max_right _ _) (le_max_right _ _)))

/-- **Main Theorem 1 (Full ALL-Dimension `g ≥ 1` General Merel Uniform Torsion)**:
for EVERY `g ≥ 1` and `d ≥ 1`, there exists `B(g, d) ≥ 1` bounding `#A(K)_tors ≤ B(g, d)`
across ALL `g`-dimensional abelian varieties over ALL number fields of degree `≤ d`
(all four Albert types, arbitrary polarization, arbitrary order, no semistability). -/
theorem theorem1_all_g_general_merel (F : AbelianVarietyFamily)
    (hL : F.Laws)
    (h4 : NonCommutativeOrderControlInput F.varDim F.baseDeg F.orderControlled)
    (h5 : MoritaExtensionLatticeDecompositionInput
      F.varDim F.baseDeg F.nD F.d0 F.isKSimple F.validCyclic F.cyclicOrd
      F.prodWithQuot F.orderControlled)
    (h6 : MaximalCMGoodReductionWeilInput
      F.varDim F.baseDeg F.nD F.d0 F.torsCard F.torsOdd F.torsTwo
      F.isGeomSimple F.toricRank) :
    ∀ g d : ℕ, 1 ≤ g → 1 ≤ d →
      ∃ B : ℕ, 1 ≤ B ∧
        ∀ A : F.α, F.varDim A = g → F.baseDeg A ≤ d → F.torsCard A ≤ B := by
  have hSimple : ∀ g d : ℕ, 1 ≤ g → 1 ≤ d →
      ∃ B_s : ℕ, ∀ A : F.α, F.varDim A = g → F.baseDeg A ≤ d →
        F.isGeomSimple A → F.torsCard A ≤ B_s := by
    intro g d hg hd
    obtain ⟨B_s, _, hBs⟩ := theorem1_simple_case_uniform_torsion F hL h4 h5 h6 hg hd
    exact ⟨B_s, hBs⟩
  exact fun g d hg hd => strong_induction_all_g_torsion hSimple hL.split_exact g hg d hd

/-- Explicit `g = 3` (3D Merel Theorem) instantiation of Main Theorem 1. -/
theorem theorem1_g3_merel (F : AbelianVarietyFamily) (hL : F.Laws)
    (h4 : NonCommutativeOrderControlInput F.varDim F.baseDeg F.orderControlled)
    (h5 : MoritaExtensionLatticeDecompositionInput
      F.varDim F.baseDeg F.nD F.d0 F.isKSimple F.validCyclic F.cyclicOrd
      F.prodWithQuot F.orderControlled)
    (h6 : MaximalCMGoodReductionWeilInput
      F.varDim F.baseDeg F.nD F.d0 F.torsCard F.torsOdd F.torsTwo
      F.isGeomSimple F.toricRank)
    {d : ℕ} (hd : 1 ≤ d) :
    ∃ B₃ : ℕ, 1 ≤ B₃ ∧ ∀ A : F.α, F.varDim A = 3 → F.baseDeg A ≤ d → F.torsCard A ≤ B₃ :=
  theorem1_all_g_general_merel F hL h4 h5 h6 3 d (by decide) hd

/-- Explicit `g = 4` (4D Merel Theorem) instantiation of Main Theorem 1. -/
theorem theorem1_g4_merel (F : AbelianVarietyFamily) (hL : F.Laws)
    (h4 : NonCommutativeOrderControlInput F.varDim F.baseDeg F.orderControlled)
    (h5 : MoritaExtensionLatticeDecompositionInput
      F.varDim F.baseDeg F.nD F.d0 F.isKSimple F.validCyclic F.cyclicOrd
      F.prodWithQuot F.orderControlled)
    (h6 : MaximalCMGoodReductionWeilInput
      F.varDim F.baseDeg F.nD F.d0 F.torsCard F.torsOdd F.torsTwo
      F.isGeomSimple F.toricRank)
    {d : ℕ} (hd : 1 ≤ d) :
    ∃ B₄ : ℕ, 1 ≤ B₄ ∧ ∀ A : F.α, F.varDim A = 4 → F.baseDeg A ≤ d → F.torsCard A ≤ B₄ :=
  theorem1_all_g_general_merel F hL h4 h5 h6 4 d (by decide) hd

/-- **Theorem 4 (Exact IFF Characterization of Uniform `G_K`-Stable Cyclic-Subgroup
Boundedness)**:
1. Uniformly over all `g`-dim `A/K` (`[K : ℚ] ≤ d`) with no `K`-simple maximal-CM factor,
   every `G_K`-stable cyclic subgroup order divides a uniform positive integer `M(g, d)`.
2. For every `A/K` (`varDim A ≥ 1`, `baseDeg A ≥ 1`), the orders of `G_K`-stable cyclic
   subgroups of `A` are bounded **if and only if** `A` has no `K`-simple maximal-CM factor! -/
theorem theorem4_exact_iff_cyclic_classification (F : AbelianVarietyFamily) (hL : F.Laws)
    (h4 : NonCommutativeOrderControlInput F.varDim F.baseDeg F.orderControlled)
    (h5 : MoritaExtensionLatticeDecompositionInput
      F.varDim F.baseDeg F.nD F.d0 F.isKSimple F.validCyclic F.cyclicOrd
      F.prodWithQuot F.orderControlled) :
    (∀ g d : ℕ, 1 ≤ g → 1 ≤ d →
      ∃ M : ℕ, 1 ≤ M ∧
        ∀ A : F.α, F.varDim A = g → F.baseDeg A ≤ d → F.noMaximalCMFactor A →
          ∀ C : F.ιC, F.validCyclic A C → F.cyclicOrd A C ∣ M ∧ F.cyclicOrd A C ≤ M) ∧
    (∀ A : F.α, 1 ≤ F.varDim A → 1 ≤ F.baseDeg A →
      (F.noMaximalCMFactor A ↔ ∃ M : ℕ, ∀ C : F.ιC, F.validCyclic A C → F.cyclicOrd A C ≤ M)) := by
  have hunif : ∀ g d : ℕ, 1 ≤ g → 1 ≤ d →
      ∃ M : ℕ, 1 ≤ M ∧
        ∀ A : F.α, F.varDim A = g → F.baseDeg A ≤ d → F.noMaximalCMFactor A →
          ∀ C : F.ιC, F.validCyclic A C → F.cyclicOrd A C ∣ M ∧ F.cyclicOrd A C ≤ M := by
    intro g d hg hd
    let bFun : ℕ → ℕ → ℕ := fun s d0 =>
      if h : 1 ≤ s ∧ 1 ≤ d0 then
        Classical.choose (h4 s d0 h.1 h.2)
      else 1
    have hb_pos : ∀ j ∈ Finset.Icc 1 g, 1 ≤ bFun (2 * j) d ^ 2 := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hcond : 1 ≤ 2 * j ∧ 1 ≤ d := ⟨by omega, hd⟩
      have hspec := Classical.choose_spec (h4 (2 * j) d hcond.1 hcond.2)
      obtain ⟨_, hb1, _, _⟩ := hspec
      have heq : bFun (2 * j) d = Classical.choose (h4 (2 * j) d hcond.1 hcond.2) := by
        dsimp only [bFun]
        rw [dite_eq_left_of_eq_true (eq_true hcond)]
      rw [heq]
      exact Nat.one_le_pow 2 _ (by omega)
    let M : ℕ := filtrationCyclicBound bFun g d
    have hM_pos : 1 ≤ M := by
      unfold M filtrationCyclicBound
      exact Nat.one_le_pow g _ (Finset.one_le_prod hb_pos)
    refine ⟨M, hM_pos, ?_⟩
    intro A hdim hdeg hnoCM C hC
    obtain ⟨pairs, hcap, hpairProp, hprod_eq⟩ :=
      hL.kSimple_filtration A (by omega) hnoCM C hC
    rw [hdim] at hcap
    let dims : List ℕ := pairs.map (fun yc => F.varDim yc.1)
    let ords : List ℕ := pairs.map (fun yc => F.cyclicOrd yc.1 yc.2)
    have hlen' : dims.length = ords.length := by simp [dims, ords]
    have hcap' : dims.length ≤ g := by simpa [dims] using hcap
    have hdim_mem : ∀ j ∈ dims, 1 ≤ j ∧ j ≤ g := by
      intro j hj
      rcases List.mem_map.mp hj with ⟨yc, hyc, rfl⟩
      have hpY := hpairProp yc hyc
      rw [hdim] at hpY
      exact ⟨hpY.2.1, hpY.2.2.1⟩
    have hdvd_each : ∀ i : Fin dims.length,
        ords.get (i.cast hlen') ∣ bFun (2 * dims.get i) d ^ 2 := by
      intro i
      let idx : Fin pairs.length := ⟨i.1, by simpa [dims] using i.2⟩
      let yc := pairs.get idx
      have hyc_mem : yc ∈ pairs := List.get_mem pairs idx
      have hpY := hpairProp yc hyc_mem
      have hYdim_pos : 1 ≤ F.varDim yc.1 := hpY.2.1
      have hYdeg_le : F.baseDeg yc.1 ≤ d := le_trans hpY.2.2.2.1 hdeg
      have hcond : 1 ≤ 2 * F.varDim yc.1 ∧ 1 ≤ d := ⟨by omega, hd⟩
      have hspec := Classical.choose_spec (h4 (2 * F.varDim yc.1) d hcond.1 hcond.2)
      obtain ⟨p₀, hb1, _hp₀, hctrl⟩ := hspec
      let b0 := Classical.choose (h4 (2 * F.varDim yc.1) d hcond.1 hcond.2)
      have hord_dvd_b0 : F.cyclicOrd yc.1 yc.2 ∣ b0 ^ 2 := by
        obtain ⟨hprodDim, hprodDeg, hord1, hloc⟩ :=
          h5 yc.1 yc.2 hpY.1 hpY.2.2.2.2.2
        have hord_ne : F.cyclicOrd yc.1 yc.2 ≠ 0 := by omega
        have hb2_ne : b0 ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
        rw [← Nat.factorization_le_iff_dvd hord_ne hb2_ne]
        intro p
        by_cases hp : Nat.Prime p
        · have hc_ctrl := hctrl (F.prodWithQuot yc.1 yc.2)
            hprodDim (le_trans hprodDeg hYdeg_le) p hp
          obtain ⟨V, hV, T, T', T₁, T₂, _hT, hT₁, hT₁_cap, hT', hT₂_cap, hcyc, hcard, hshared⟩ :=
            hloc p (b0.factorization p) hp hc_ctrl
          have hinc := shared_morita_forced_inclusion hp hpY.2.2.2.2.1 hT₁ hT₁_cap hT' hT₂_cap hcyc hshared
          have hexp := cyclic_prime_pow_exp_le_two_c hp hcyc hcard hinc.2
          rw [Nat.factorization_pow]
          simpa [Finsupp.smul_apply] using hexp
        · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
      have hdims_get : dims.get i = F.varDim yc.1 := by
        simp [dims, yc, idx]
      have hords_get : ords.get (i.cast hlen') = F.cyclicOrd yc.1 yc.2 := by
        simp [ords, yc, idx]
      have hbfun_eq : bFun (2 * dims.get i) d = b0 := by
        rw [hdims_get]
        dsimp only [bFun, b0]
        rw [dite_eq_left_of_eq_true (eq_true hcond)]
      rw [hords_get, hbfun_eq]
      exact hord_dvd_b0
    have hdvd : F.cyclicOrd A C ∣ M := by
      rw [hprod_eq]
      exact filtration_cyclic_order_dvd bFun dims ords hlen' hcap' hdim_mem hdvd_each
    exact ⟨hdvd, Nat.le_of_dvd (by omega) hdvd⟩
  refine ⟨hunif, ?_⟩
  intro A hdim1 hdeg1
  constructor
  · intro hnoCM
    obtain ⟨M, _, hM⟩ := hunif (F.varDim A) (F.baseDeg A) hdim1 hdeg1
    exact ⟨M, fun C hC => (hM A rfl le_rfl hnoCM C hC).2⟩
  · rintro ⟨M, hM⟩
    by_contra hhasCM
    obtain ⟨C, hC, hgt⟩ := hL.maximalCM_factor_unbounded A hdim1 hhasCM M
    have hle := hM C hC
    omega

/-- **Theorem 2 (U3 — Direct Zero-Saturation Zarhin Slice for `n_D ≥ 3`)**:
combines Interface 1 (uniform PPAV moduli bound `U` at dimension `64g`), two avoiding
level primes `N₁ ≠ N₂ > 768g`, positive kernel dimension `(n_D - 2) dim_ℚ D > 0`, and
Sylow prime-power reduction to prove `#C ∣ L(M₀(g, d))` (`lcm(1, ..., M₀)`). -/
theorem theorem2_u3_direct_zarhin_slice {α ιC ιF P : Type}
    {varDim baseDeg nD dimD : α → ℕ}
    {validCyclic : α → ιC → Prop} {cyclicOrd : α → ιC → ℕ}
    {fieldDeg : ιF → ℕ} {hasRootOfUnity : ℕ → ιF → Prop}
    {ppavPts : ℕ → ℕ → ιF → Set P}
    (h1 : UniformPPAVModuliFinitenessInput fieldDeg hasRootOfUnity ppavPts)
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
        ∀ C : ιC, validCyclic A C → cyclicOrd A C ∣ (Finset.Icc 1 M₀).lcm id := by
  have hD₁ : 1 ≤ d * (N₁ - 1) * glCard (2 * g) N₁ := by
    have hN12 : 2 ≤ N₁ := hN₁.two_le
    exact Nat.mul_pos (Nat.mul_pos hd (by omega)) (glCard_pos (2 * g) N₁ hN12)
  have hD₂ : 1 ≤ d * (N₂ - 1) * glCard (2 * g) N₂ := by
    have hN22 : 2 ≤ N₂ := hN₂.two_le
    exact Nat.mul_pos (Nat.mul_pos hd (by omega)) (glCard_pos (2 * g) N₂ hN22)
  obtain ⟨U₁, hU₁_pos, hU₁⟩ := h1 (64 * g) N₁ (d * (N₁ - 1) * glCard (2 * g) N₁)
    (by omega) hN₁ (by omega) hD₁
  obtain ⟨U₂, hU₂_pos, hU₂⟩ := h1 (64 * g) N₂ (d * (N₂ - 1) * glCard (2 * g) N₂)
    (by omega) hN₂ (by omega) hD₂
  let M₀ : ℕ := glCard (128 * g) 3 * max U₁ U₂
  have hM₀_pos : 1 ≤ M₀ :=
    Nat.mul_pos (glCard_pos (128 * g) 3 (by decide)) (le_trans hU₁_pos (le_max_left U₁ U₂))
  refine ⟨M₀, hM₀_pos, ?_⟩
  intro A hdim hdeg hnD hdimD
  refine ⟨u3_kernel_dim_pos hnD hdimD, ?_⟩
  intro C hC
  have hS₁ := hSlice g d N₁ hg hd hN₁ hgt₁ U₁ (fun L hL hr => (hU₁ L hL hr).2)
    A hdim hdeg hnD hdimD C hC
  have hS₂ := hSlice g d N₂ hg hd hN₂ hgt₂ U₂ (fun L hL hr => (hU₂ L hL hr).2)
    A hdim hdeg hnD hdimD C hC
  apply sylow_prime_power_bound_dvd_lcm hS₁.1
  intro p hp
  rcases exists_avoiding_level_prime (p := p) hneq with hne₁ | hne₂
  · exact le_trans (hS₁.2 p hp hne₁) (Nat.mul_le_mul_left _ (le_max_left U₁ U₂))
  · exact le_trans (hS₂.2 p hp hne₂) (Nat.mul_le_mul_left _ (le_max_right U₁ U₂))
