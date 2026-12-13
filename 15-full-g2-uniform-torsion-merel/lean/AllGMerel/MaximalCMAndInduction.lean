import Mathlib
import AllGMerel.CommunityInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Maximal CM Potential Good Reduction, Weil Bounds at `v | 2, 3`, and Strong Induction on `g`

Formalizes Wave 13D §6.3:
1. Exact `|GL_m(𝔽_q)|` positivity and Silverberg / level-5 degree factors `d'_g`, `d''_g`.
2. Maximal CM (`n_D * d_0 = 1`) semistable toric rank exclusion (`2g ∣ t` and `t ≤ g` → `t = 0`).
3. Potential good reduction + coprime torsion splitting + Weil bound at `v | 2, 3`:
   `#A(K)_tors ≤ (1 + 2^{d''_g / 2})^{2g} (1 + 3^{d''_g / 2})^{2g}`.
4. Universal-in-`d` strong induction on `g ≥ 1` over `k = K(A[3])` closing all split
   varieties `0 → B → A_k → C → 0`.
-/

/-- Exact cardinality of `GL_m(𝔽_q)` for prime power `q`. -/
def glCard (m q : ℕ) : ℕ :=
  ∏ i : Fin m, (q ^ m - q ^ (i : ℕ))

/-- Silverberg degree bound `d'_g = d * |GL_{2g}(𝔽_3)|` for `k = K(A[3])`. -/
def silverbergDeg (g d : ℕ) : ℕ :=
  d * glCard (2 * g) 3

/-- Level-5 degree bound `d''_g = d'_g * |GL_{2g}(𝔽_5)|` for `k' = k(A[5])`. -/
def level5Deg (g d' : ℕ) : ℕ :=
  d' * glCard (2 * g) 5

/-- Real-valued maximal CM Weil bound `(1 + 2^{d''/2})^{2g} * (1 + 3^{d''/2})^{2g}`. -/
noncomputable def maximalCMWeilBoundReal (g d'' : ℕ) : ℝ :=
  (1 + (2 : ℝ) ^ ((d'' : ℝ) / 2)) ^ (2 * g) * (1 + (3 : ℝ) ^ ((d'' : ℝ) / 2)) ^ (2 * g)

/-- Integer ceiling of the maximal CM Weil bound. -/
noncomputable def maximalCMWeilBound (g d'' : ℕ) : ℕ :=
  ⌈maximalCMWeilBoundReal g d''⌉₊

/-- Positivity of `|GL_m(𝔽_q)|` for every `q ≥ 2`. -/
theorem glCard_pos (m q : ℕ) (hq : 2 ≤ q) : 1 ≤ glCard m q := by
  unfold glCard
  apply Finset.one_le_prod
  intro i _
  have hlt : q ^ (i : ℕ) < q ^ m := Nat.pow_lt_pow_right (by omega) i.isLt
  omega

/-- Silverberg degree positivity and monotonicity. -/
theorem silverbergDeg_pos (g d : ℕ) (hd : 1 ≤ d) : 1 ≤ silverbergDeg g d := by
  unfold silverbergDeg
  exact Nat.mul_pos hd (glCard_pos (2 * g) 3 (by decide))

theorem silverbergDeg_mono (g : ℕ) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    silverbergDeg g d₁ ≤ silverbergDeg g d₂ :=
  Nat.mul_le_mul_right _ h

theorem le_silverbergDeg (g d : ℕ) : d ≤ silverbergDeg g d := by
  unfold silverbergDeg
  exact Nat.le_mul_of_pos_right d (glCard_pos (2 * g) 3 (by decide))

/-- Level-5 degree positivity and monotonicity. -/
theorem level5Deg_pos (g d' : ℕ) (hd' : 1 ≤ d') : 1 ≤ level5Deg g d' := by
  unfold level5Deg
  exact Nat.mul_pos hd' (glCard_pos (2 * g) 5 (by decide))

theorem level5Deg_mono (g : ℕ) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    level5Deg g d₁ ≤ level5Deg g d₂ :=
  Nat.mul_le_mul_right _ h

/-- Maximal CM toric rank exclusion (Wave 13D §6.3): since `[D : ℚ] = 2g` acts unitally
on `X^*(T_s) ⊗ ℚ` of dimension `t ≤ g`, divisibility `2g ∣ t` forces `t = 0`. -/
theorem maximalCM_toricRank_eq_zero {g t : ℕ} (hg : 1 ≤ g) (ht_le : t ≤ g)
    (hdvd : 2 * g ∣ t) : t = 0 := by
  rcases hdvd with ⟨k, rfl⟩
  cases k with
  | zero => simp
  | succ k =>
    have : 2 * g ≤ 2 * g * (k + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
    omega

/-- Monotonicity of the real Weil bound in the residue degree. -/
theorem maximalCMWeilBoundReal_mono_deg (g : ℕ) {a b : ℕ} (hab : a ≤ b) :
    maximalCMWeilBoundReal g a ≤ maximalCMWeilBoundReal g b := by
  unfold maximalCMWeilBoundReal
  have habR : (a : ℝ) / 2 ≤ (b : ℝ) / 2 := by
    apply div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) (by norm_num)
  have h2 : (2 : ℝ) ^ ((a : ℝ) / 2) ≤ (2 : ℝ) ^ ((b : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) habR
  have h3 : (3 : ℝ) ^ ((a : ℝ) / 2) ≤ (3 : ℝ) ^ ((b : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) habR
  have h2pos : 0 ≤ 1 + (2 : ℝ) ^ ((a : ℝ) / 2) := by positivity
  have h3pos : 0 ≤ 1 + (3 : ℝ) ^ ((a : ℝ) / 2) := by positivity
  have hp2 : (1 + (2 : ℝ) ^ ((a : ℝ) / 2)) ^ (2 * g) ≤
      (1 + (2 : ℝ) ^ ((b : ℝ) / 2)) ^ (2 * g) :=
    pow_le_pow_left₀ h2pos (by linarith) (2 * g)
  have hp3 : (1 + (3 : ℝ) ^ ((a : ℝ) / 2)) ^ (2 * g) ≤
      (1 + (3 : ℝ) ^ ((b : ℝ) / 2)) ^ (2 * g) :=
    pow_le_pow_left₀ h3pos (by linarith) (2 * g)
  exact mul_le_mul hp2 hp3 (by positivity) (by positivity)

/-- Complete maximal CM uniform torsion bound (`n_D * d_0 = 1`) via potential good
reduction (`t = 0`) and Weil bounds at `v | 2, 3` (Wave 13D §6.3). -/
theorem maximalCM_uniform_torsion_bound {α : Type}
    {varDim baseDeg nD d0 torsCard torsOdd torsTwo : α → ℕ}
    {isGeomSimple : α → Prop}
    {toricRank : α → ℕ → ℕ}
    (hCM : MaximalCMGoodReductionWeilInput
      varDim baseDeg nD d0 torsCard torsOdd torsTwo isGeomSimple toricRank)
    {g d' : ℕ} (hg : 1 ≤ g)
    (A : α) (hdim : varDim A = g) (hdeg : baseDeg A ≤ d')
    (hsimp : isGeomSimple A) (hnd1 : nD A * d0 A = 1) :
    (∀ v : ℕ, toricRank A v = 0) ∧
    (torsCard A : ℝ) ≤ maximalCMWeilBoundReal g (level5Deg g d') ∧
    torsCard A ≤ maximalCMWeilBound g (level5Deg g d') := by
  subst hdim
  have hA := hCM A (by omega) hsimp hnd1
  have ht0 : ∀ v : ℕ, toricRank A v = 0 := by
    intro v
    obtain ⟨hle, hdvd⟩ := hA.1 v
    exact maximalCM_toricRank_eq_zero hg hle hdvd
  obtain ⟨hsplit, d₂, d₃, hd₂, hd₃, hW2, hW3⟩ := hA.2 ht0
  have hd_le : baseDeg A * glCard (2 * varDim A) 5 ≤ level5Deg (varDim A) d' :=
    level5Deg_mono (varDim A) hdeg
  have hd₂' : d₂ ≤ level5Deg (varDim A) d' := le_trans hd₂ hd_le
  have hd₃' : d₃ ≤ level5Deg (varDim A) d' := le_trans hd₃ hd_le
  have h2mono : (1 + (2 : ℝ) ^ ((d₂ : ℝ) / 2)) ^ (2 * varDim A) ≤
      (1 + (2 : ℝ) ^ ((level5Deg (varDim A) d' : ℝ) / 2)) ^ (2 * varDim A) := by
    apply pow_le_pow_left₀ (by positivity)
    have hr : (d₂ : ℝ) / 2 ≤ (level5Deg (varDim A) d' : ℝ) / 2 :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hd₂') (by norm_num)
    linarith [Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hr]
  have h3mono : (1 + (3 : ℝ) ^ ((d₃ : ℝ) / 2)) ^ (2 * varDim A) ≤
      (1 + (3 : ℝ) ^ ((level5Deg (varDim A) d' : ℝ) / 2)) ^ (2 * varDim A) := by
    apply pow_le_pow_left₀ (by positivity)
    have hr : (d₃ : ℝ) / 2 ≤ (level5Deg (varDim A) d' : ℝ) / 2 :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hd₃') (by norm_num)
    linarith [Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hr]
  have hOdd : (torsOdd A : ℝ) ≤ (1 + (2 : ℝ) ^ ((level5Deg (varDim A) d' : ℝ) / 2)) ^ (2 * varDim A) :=
    le_trans hW2 h2mono
  have hTwo : (torsTwo A : ℝ) ≤ (1 + (3 : ℝ) ^ ((level5Deg (varDim A) d' : ℝ) / 2)) ^ (2 * varDim A) :=
    le_trans hW3 h3mono
  have hReal : (torsCard A : ℝ) ≤ maximalCMWeilBoundReal (varDim A) (level5Deg (varDim A) d') := by
    rw [hsplit, Nat.cast_mul]
    unfold maximalCMWeilBoundReal
    exact mul_le_mul hOdd hTwo (by positivity) (by positivity)
  have hNat : torsCard A ≤ maximalCMWeilBound (varDim A) (level5Deg (varDim A) d') := by
    unfold maximalCMWeilBound
    exact (Nat.cast_le (α := ℝ)).mp (le_trans hReal (Nat.le_ceil _))
  exact ⟨ht0, hReal, hNat⟩

/-- Universal-in-`d` strong induction on dimension `g ≥ 1` (Wave 13D §6.3):
given a uniform torsion bound on all geometrically simple varieties of every dimension
`g ≥ 1` and degree `d ≥ 1`, together with exact-sequence splitting
`0 → B → A_k → C → 0` over `k = K(A[3])` (`[k : ℚ] ≤ d * |GL_{2g}(𝔽_3)|`) for
geometrically non-simple varieties, there exists a uniform bound `B(g, d)` for ALL
abelian varieties of dimension `g` over fields of degree `≤ d`. -/
theorem strong_induction_all_g_torsion {α : Type}
    {varDim baseDeg torsCard : α → ℕ}
    {isGeomSimple : α → Prop}
    (hSimple : ∀ g d : ℕ, 1 ≤ g → 1 ≤ d →
      ∃ B_s : ℕ, ∀ A : α, varDim A = g → baseDeg A ≤ d → isGeomSimple A → torsCard A ≤ B_s)
    (hSplit : ∀ A : α, 1 ≤ varDim A → ¬ isGeomSimple A →
      ∃ B C : α, 1 ≤ varDim B ∧ 1 ≤ varDim C ∧
        varDim B + varDim C = varDim A ∧
        baseDeg B ≤ silverbergDeg (varDim A) (baseDeg A) ∧
        baseDeg C ≤ silverbergDeg (varDim A) (baseDeg A) ∧
        torsCard A ≤ torsCard B * torsCard C) :
    ∀ g : ℕ, 1 ≤ g → ∀ d : ℕ, 1 ≤ d →
      ∃ B : ℕ, 1 ≤ B ∧
        ∀ A : α, varDim A = g → baseDeg A ≤ d → torsCard A ≤ B := by
  intro g
  induction g using Nat.strongRecOn with
  | ind g ih =>
    intro hg d hd
    obtain ⟨B_s, hBs⟩ := hSimple g d hg hd
    let d' : ℕ := silverbergDeg g d
    have hd' : 1 ≤ d' := silverbergDeg_pos g d hd
    let splitBound : ℕ → ℕ := fun g₁ =>
      if h : 1 ≤ g₁ ∧ g₁ < g then
        let B₁ := Classical.choose (ih g₁ h.2 h.1 d' hd')
        let B₂ := Classical.choose (ih (g - g₁) (by omega) (by omega) d' hd')
        B₁ * B₂
      else 1
    let B : ℕ := max 1 (max B_s ((Finset.Ioo 0 g).sup splitBound))
    refine ⟨B, le_max_left _ _, ?_⟩
    intro A hdim hdeg
    by_cases hsimp : isGeomSimple A
    · exact le_trans (hBs A hdim hdeg hsimp)
        (le_trans (le_max_left _ _) (le_max_right _ _))
    · obtain ⟨Bvar, Cvar, hB1, hC1, hsum, hdegB, hdegC, hmul⟩ := hSplit A (by omega) hsimp
      rw [hdim] at hsum hdegB hdegC
      have hg₁_lt : varDim Bvar < g := by omega
      have hCdim : varDim Cvar = g - varDim Bvar := by omega
      have hdegB' : baseDeg Bvar ≤ d' :=
        le_trans hdegB (silverbergDeg_mono g hdeg)
      have hdegC' : baseDeg Cvar ≤ d' :=
        le_trans hdegC (silverbergDeg_mono g hdeg)
      have hspec₁ := Classical.choose_spec (ih (varDim Bvar) hg₁_lt hB1 d' hd')
      have hspec₂ := Classical.choose_spec (ih (g - varDim Bvar) (by omega) (by omega) d' hd')
      have hBbound : torsCard Bvar ≤
          Classical.choose (ih (varDim Bvar) hg₁_lt hB1 d' hd') :=
        hspec₁.2 Bvar rfl hdegB'
      have hCbound : torsCard Cvar ≤
          Classical.choose (ih (g - varDim Bvar) (by omega) (by omega) d' hd') :=
        hspec₂.2 Cvar hCdim hdegC'
      have hprod_le : torsCard A ≤ splitBound (varDim Bvar) := by
        have hcond : 1 ≤ varDim Bvar ∧ varDim Bvar < g := ⟨hB1, hg₁_lt⟩
        have hsb : splitBound (varDim Bvar) =
            Classical.choose (ih (varDim Bvar) hg₁_lt hB1 d' hd') *
            Classical.choose (ih (g - varDim Bvar) (by omega) (by omega) d' hd') := by
          dsimp only [splitBound]
          rw [dite_eq_left_of_eq_true (eq_true hcond)]
        rw [hsb]
        exact le_trans hmul (Nat.mul_le_mul hBbound hCbound)
      have hmem : varDim Bvar ∈ Finset.Ioo 0 g :=
        Finset.mem_Ioo.mpr ⟨by omega, hg₁_lt⟩
      have hsup : splitBound (varDim Bvar) ≤ (Finset.Ioo 0 g).sup splitBound :=
        Finset.le_sup (f := splitBound) hmem
      exact le_trans hprod_le (le_trans hsup (le_trans (le_max_right _ _) (le_max_right _ _)))
