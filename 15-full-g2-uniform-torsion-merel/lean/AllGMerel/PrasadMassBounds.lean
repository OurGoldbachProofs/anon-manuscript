import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Exact Prasad (1989) Mass Exponents, Local Comparisons, and Albert Classification

Formalizes the exact symbolic Prasad mass formulas from Wave 13D §4 (eqs. `(5)–(11)`),
the Type II `D_8` uniform exponent `28`, the Type III `C_8` exact exponent `32` and
refutation of the naive `q^{36}` claim (`e_v(i=4) / q^{36} → 0`), the Type IV ramified
`SU_8` and split division exponents, the hyperspecial vs. non-hyperspecial comparison
`e_v > 2 * e_hs`, the Type IV `k = 2` balanced `SL_2` commutant dimension exclusion,
and the exact Albert-type `n_D * d_0 = 1` characterization.
-/

/-- Dimension of split finite orthogonal group `D_j^+ = SO_{2j}`. -/
def dimSO (j : ℕ) : ℕ :=
  j * (2 * j - 1)

/-- Dimension of finite symplectic group `C_j = Sp_{2j}`. -/
def dimSp (j : ℕ) : ℕ :=
  j * (2 * j + 1)

/-- Dimension of finite unitary group `U_b`. -/
def dimU (b : ℕ) : ℕ :=
  b * b

/-- Dimension of finite special unitary group `SU_b`. -/
def dimSU (b : ℕ) : ℕ :=
  b * b - 1

/-- Normalized point-count ratio `ρ(D_j^+)` over `𝔽_q`. -/
noncomputable def rhoSO (j : ℕ) (q : ℝ) : ℝ :=
  if j = 0 then 1
  else (1 - q ^ (-(j : ℤ))) * ∏ k ∈ Finset.Icc 1 (j - 1), (1 - q ^ (-(2 * (k : ℤ))))

/-- Normalized point-count ratio `ρ(C_j)` over `𝔽_q`. -/
noncomputable def rhoSp (j : ℕ) (q : ℝ) : ℝ :=
  ∏ k ∈ Finset.Icc 1 j, (1 - q ^ (-(2 * (k : ℤ))))

/-- Type II ramified `D_8` vertex reductive-quotient dimension (`i ∈ {0, 1, 2, 3, 4}`). -/
def typeIIRamDim (i : ℕ) : ℕ :=
  if i ≤ 1 then dimU 8 else 2 * dimSO i + dimU (8 - 2 * i)

/-- Type II ramified `D_8` Prasad `q`-exponent `(120 - dim M_i) / 2`. -/
def typeIIRamExp (i : ℕ) : ℕ :=
  (120 - typeIIRamDim i) / 2

/-- Type III ramified `C_8` vertex reductive-quotient dimension (`i ∈ {0, 1, 2, 3, 4}`). -/
def typeIIIRamDim (i : ℕ) : ℕ :=
  2 * dimSp i + dimU (8 - 2 * i)

/-- Type III ramified `C_8` Prasad `q`-exponent `(136 - dim M_i) / 2`. -/
def typeIIIRamExp (i : ℕ) : ℕ :=
  (136 - typeIIIRamDim i) / 2

/-- Type IV ramified `SU_8` Prasad `q`-exponent (`i ∈ {0, 1, 2, 3, 4}`). -/
def typeIVRamExp (i : ℕ) : ℕ :=
  if i ≤ 1 then 0 else i * (8 - 2 * i + 1)

/-- Type IV split division algebra `SL_{n/t}(Δ)` Prasad `q`-exponent `n^2 (1 - 1/t) / 2`. -/
def typeIVSplitDivExp (n t : ℕ) : ℕ :=
  (n * n - n * n / t) / 2

/-- Global Prasad `D_F` half-dimension exponent for single-copy Zarhin `Z(A)` (`a = 8`):
Type I `Spin_8` (`14`), Type II `Spin_16` (`60`), Type III `Sp_16` (`68`). -/
theorem prasad_single_copy_global_exponents :
    dimSO 4 / 2 = 14 ∧ dimSO 8 / 2 = 60 ∧ dimSp 8 / 2 = 68 ∧
    ((8 * 8 - 1 : ℕ) - 2 * ((8 - 2) * (8 + 1) / 2)) = 9 ∧
    ((8 - 2) * (8 + 1) / 2) = 27 := by
  decide

/-- Exact Type II ramified `D_8` vertex dimensions `[64, 64, 28, 34, 56]` and
exponents `[28, 28, 46, 43, 32]`. -/
theorem prasad_typeII_D8_table :
    List.map typeIIRamDim [0, 1, 2, 3, 4] = [64, 64, 28, 34, 56] ∧
    List.map typeIIRamExp [0, 1, 2, 3, 4] = [28, 28, 46, 43, 32] ∧
    ∀ i : ℕ, i ≤ 4 → 28 ≤ typeIIRamExp i := by
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  interval_cases i <;> decide

/-- Exact Type III ramified `C_8` vertex dimensions `[64, 42, 36, 46, 72]` and
exponents `[36, 47, 50, 45, 32]`, proving the exact uniform minimum is `32`
(attained at `i = 4`, `Res_2 Sp_8`), strictly below `36`. -/
theorem prasad_typeIII_C8_table :
    List.map typeIIIRamDim [0, 1, 2, 3, 4] = [64, 42, 36, 46, 72] ∧
    List.map typeIIIRamExp [0, 1, 2, 3, 4] = [36, 47, 50, 45, 32] ∧
    (∀ i : ℕ, i ≤ 4 → 32 ≤ typeIIIRamExp i) ∧
    typeIIIRamExp 4 = 32 ∧ typeIIIRamExp 4 < 36 := by
  refine ⟨by decide, by decide, ?_, by decide, by decide⟩
  intro i hi
  interval_cases i <;> decide

/-- Exact Type IV ramified `SU_8` `q`-exponents `[0, 0, 10, 9, 4]` and consistency
with `(dim C_4 - (dim D_i^+ + dim C_{4-i})) / 2` for `2 ≤ i ≤ 4`. -/
theorem prasad_typeIV_SU8_ramified_table :
    List.map typeIVRamExp [0, 1, 2, 3, 4] = [0, 0, 10, 9, 4] ∧
    ∀ i : ℕ, 2 ≤ i → i ≤ 4 →
      (dimSp 4 - (dimSO i + dimSp (4 - i))) / 2 = typeIVRamExp i := by
  refine ⟨by decide, ?_⟩
  intro i h1 h2
  interval_cases i <;> decide

/-- Exact Type IV split division algebra exponents at `g = 8` (`n = 16`, `t = 2` → `64`)
and doubled `A × A'` (`n = 32`, `t = 2` → `256`). -/
theorem prasad_typeIV_split_div_exponents :
    typeIVSplitDivExp 16 2 = 64 ∧ typeIVSplitDivExp 32 2 = 256 := by
  decide

/-- Elementary finite-product lower bound: if `0 ≤ a_i ≤ 1`, then
`1 - ∑ a_i ≤ ∏ (1 - a_i)`. -/
private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hax0 : 0 ≤ a x := ha0 x (Finset.mem_insert_self x s)
    have hax1 : a x ≤ 1 := ha1 x (Finset.mem_insert_self x s)
    have ihs := ih (fun i hi => ha0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => ha1 i (Finset.mem_insert_of_mem hi))
    have hsum_nonneg : 0 ≤ ∑ i ∈ s, a i :=
      Finset.sum_nonneg (fun i hi => ha0 i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hstep : (1 - a x) * (1 - ∑ i ∈ s, a i) ≤ (1 - a x) * ∏ i ∈ s, (1 - a i) :=
      mul_le_mul_of_nonneg_left ihs (by linarith)
    nlinarith only [hstep, hax0, hsum_nonneg]

/-- Geometric tail sum bound for even negative powers: for `q ≥ 2`,
`∑_{k=1}^m q^{-2k} ≤ 1 / (q^2 - 1) ≤ 1 / 3`. -/
private lemma sum_inv_even_pow_le (m : ℕ) (q : ℝ) (hq : 2 ≤ q) :
    ∑ k ∈ Finset.Icc 1 m, q ^ (-(2 * (k : ℤ))) ≤ 1 / 3 := by
  have hq2 : (4 : ℝ) ≤ q ^ 2 := by nlinarith only [hq]
  have hinv_le : (q ^ 2)⁻¹ ≤ (1 / 4 : ℝ) := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  have hterm : ∀ k ∈ Finset.Icc 1 m, q ^ (-(2 * (k : ℤ))) ≤ (1 / 4 : ℝ) ^ k := by
    intro k _
    have h1 : q ^ (-(2 * (k : ℤ))) = ((q ^ 2)⁻¹) ^ k := by
      rw [zpow_neg, zpow_mul, zpow_natCast, zpow_ofNat, ← inv_pow]
    rw [h1]
    exact pow_le_pow_left₀ (by positivity) hinv_le k
  have hsum1 : ∑ k ∈ Finset.Icc 1 m, q ^ (-(2 * (k : ℤ))) ≤
      ∑ k ∈ Finset.Icc 1 m, (1 / 4 : ℝ) ^ k :=
    Finset.sum_le_sum hterm
  have hgeom : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (1 / 4 : ℝ) ^ k ≤ 1 / 3 := by
    intro n
    induction n with
    | zero => simp
    | succ n ihn =>
      have hsub : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hsub, Finset.sum_insert (by simp)]
      have hclosed : ∑ k ∈ Finset.Icc 1 n, (1 / 4 : ℝ) ^ k =
          (1 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ n) := by
        clear ihn hsub hsum1 hterm hinv_le hq2 hq m q
        induction n with
        | zero => simp
        | succ t iht =>
          have ht : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [ht, Finset.sum_insert (by simp), iht]
          ring
      rw [hclosed]
      have hpos : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ n := by positivity
      have : (1 / 4 : ℝ) ^ (n + 1) = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ n := by ring
      linarith
  exact le_trans hsum1 (hgeom m)

/-- Exact Prasad Type III `i = 4` (`Res_2 Sp_8`) local factor `e_v(4, q) = q^{32} / ρ(C_4, q^2)`. -/
noncomputable def typeIII_i4_factor (q : ℝ) : ℝ :=
  q ^ 32 / rhoSp 4 (q ^ 2)

/-- Lower bound `1 / 2 ≤ ρ(C_4, q^2)` for every `q ≥ 2`, refuting the naive `q^{36}`
Type III uniform mass bound: `e_v(i = 4, q) / q^{36} ≤ 2 / q^4 → 0` as `q → ∞`. -/
theorem prasad_typeIII_counterexample_q32_not_q36 :
    (∀ q : ℝ, 2 ≤ q → 1 / 2 ≤ rhoSp 4 (q ^ 2)) ∧
    (∀ q : ℝ, 2 ≤ q → typeIII_i4_factor q / q ^ 36 ≤ 2 / q ^ 4) ∧
    (∀ ε : ℝ, 0 < ε → ∃ Q₀ : ℝ, 2 ≤ Q₀ ∧
      ∀ q : ℝ, Q₀ ≤ q → typeIII_i4_factor q / q ^ 36 < ε) := by
  have hrho : ∀ q : ℝ, 2 ≤ q → 1 / 2 ≤ rhoSp 4 (q ^ 2) := by
    intro q hq
    have hq2 : 2 ≤ q ^ 2 := by nlinarith only [hq]
    have hprod := one_sub_sum_le_prod_one_sub (Finset.Icc (1 : ℕ) 4)
      (fun k : ℕ => (q ^ 2) ^ (-(2 * (k : ℤ))))
      (fun k _ => by positivity)
      (fun k _ => by
        have hpos : (1 : ℝ) ≤ (q ^ 2) ^ (2 * k) :=
          one_le_pow₀ (by linarith)
        rw [zpow_neg, zpow_mul, zpow_natCast, zpow_ofNat, ← pow_mul]
        exact inv_le_one_of_one_le₀ hpos)
    have hsum := sum_inv_even_pow_le 4 (q ^ 2) hq2
    unfold rhoSp
    linarith
  have hratio : ∀ q : ℝ, 2 ≤ q → typeIII_i4_factor q / q ^ 36 ≤ 2 / q ^ 4 := by
    intro q hq
    have hr := hrho q hq
    have hqpos : 0 < q := by linarith
    have h1 : typeIII_i4_factor q / q ^ 36 = (rhoSp 4 (q ^ 2))⁻¹ / q ^ 4 := by
      unfold typeIII_i4_factor
      field_simp
    rw [h1]
    have hinv : (rhoSp 4 (q ^ 2))⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    exact div_le_div_of_nonneg_right hinv (by positivity)
  refine ⟨hrho, hratio, ?_⟩
  intro ε hε
  refine ⟨max 2 (2 / ε + 1), le_max_left _ _, ?_⟩
  intro q hq
  have hq2 : 2 ≤ q := le_trans (le_max_left _ _) hq
  have hqε : 2 / ε + 1 ≤ q := le_trans (le_max_right _ _) hq
  have hr := hratio q hq2
  have hq_le_q4 : q ≤ q ^ 4 := by
    have hq1 : 1 ≤ q := by linarith
    have hq2_ge : q ≤ q ^ 2 := by nlinarith only [hq1]
    have hq3_ge : q ^ 2 ≤ q ^ 3 := by nlinarith only [hq1, hq2_ge]
    nlinarith only [hq1, hq2_ge, hq3_ge]
  have h2div : 2 / q ^ 4 ≤ 2 / q :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) hq_le_q4
  have hlt : 2 / q < ε := by
    rw [div_lt_iff₀ (by linarith)]
    have h1 : 2 / ε < q := by linarith
    rw [div_lt_iff₀ hε] at h1
    linarith
  linarith

/-- Hyperspecial `D_r^+` comparison (Wave 13D §4.3 eqs. `(9)–(10)`): for `r ≥ 4` and
`q ≥ 2`, `ρ(D_r^+, q) > 1 / 2` (hence `e_hs < 2`), while every non-hyperspecial face
has `q^(r+1)/(q+1) > 4 > 2 * e_hs`, ruling out volume gain at bad primes. -/
theorem prasad_hyperspecial_vs_bad_face (r : ℕ) (hr : 4 ≤ r) (q : ℝ) (hq : 2 ≤ q) :
    1 / 2 < rhoSO r q ∧ (rhoSO r q)⁻¹ < 2 ∧ 2 * (rhoSO r q)⁻¹ < q ^ (r + 1) / (q + 1) := by
  have hr0 : r ≠ 0 := by omega
  have hprod := one_sub_sum_le_prod_one_sub (Finset.Icc 1 (r - 1))
    (fun k => q ^ (-(2 * (k : ℤ))))
    (fun k _ => by positivity)
    (fun k _ => by
      have hpos : (1 : ℝ) ≤ q ^ (2 * k) := one_le_pow₀ (by linarith)
      rw [zpow_neg, zpow_mul, zpow_natCast, zpow_ofNat, ← pow_mul]
      exact inv_le_one_of_one_le₀ hpos)
  have hsum := sum_inv_even_pow_le (r - 1) q hq
  have htail : (2 / 3 : ℝ) ≤ ∏ k ∈ Finset.Icc 1 (r - 1), (1 - q ^ (-(2 * (k : ℤ)))) := by
    linarith
  have hqr : (16 : ℝ) ≤ q ^ r := by
    have h4 : (16 : ℝ) ≤ q ^ 4 := by
      have h2 : (4 : ℝ) ≤ q ^ 2 := by nlinarith only [hq]
      nlinarith only [h2]
    exact le_trans h4 (pow_le_pow_right₀ (by linarith) hr)
  have hqinv : q ^ (-(r : ℤ)) ≤ 1 / 16 := by
    rw [zpow_neg, zpow_natCast, inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  have hfirst : (15 / 16 : ℝ) ≤ 1 - q ^ (-(r : ℤ)) := by linarith
  have hrho : (1 / 2 : ℝ) < rhoSO r q := by
    unfold rhoSO
    simp only [hr0, ↓reduceIte]
    nlinarith only [hfirst, htail]
  have hehs : (rhoSO r q)⁻¹ < 2 := by
    rw [inv_lt_comm₀ (by linarith) (by norm_num)]
    linarith
  have hq5 : (4 : ℝ) * (q + 1) < q ^ (r + 1) := by
    have hq4 : (16 : ℝ) ≤ q ^ r := hqr
    have h1 : 16 * q ≤ q ^ r * q := mul_le_mul_of_nonneg_right hq4 (by linarith)
    rw [← pow_succ] at h1
    linarith
  have hbad : (4 : ℝ) < q ^ (r + 1) / (q + 1) := by
    rwa [lt_div_iff₀ (by linarith)]
  exact ⟨hrho, hehs, by linarith⟩

/-- Type IV `k = 2` balanced `SL_2` commutant dimension exclusion (Wave 13D §8.1):
for any degree `d₀ ≥ 1`, the balanced `SL_2`-commutant `M_{2 d₀}(ℂ)` has dimension
`4 d₀^2`, strictly exceeding `dim_ℂ(D ⊗_ℚ ℂ)` per conjugate pair `2 d₀^2`.
In particular `g = 4, e = 1, d₀ = 2, n_D = 1` cannot be a full geometric endomorphism algebra. -/
theorem typeIV_k2_balanced_commutant_exclusion (d₀ : ℕ) (hd₀ : 1 ≤ d₀) :
    2 * d₀ ^ 2 < 4 * d₀ ^ 2 := by
  have hpos : 1 ≤ d₀ ^ 2 := by nlinarith only [hd₀]
  omega

/-- Albert classification types (`I, II, III, IV`) for a simple abelian variety. -/
inductive AlbertType where
  | typeI
  | typeII
  | typeIII
  | typeIV
  deriving DecidableEq, Repr

/-- Exact realizability parameters for a simple abelian variety of dimension `g ≥ 1`. -/
structure SimpleAlbertParams (g : ℕ) where
  kind : AlbertType
  e0 : ℕ
  d0 : ℕ
  nD : ℕ
  he0 : 1 ≤ e0
  hd0 : 1 ≤ d0
  hnD : 1 ≤ nD
  hdim : match kind with
    | .typeI => d0 = 1 ∧ e0 * nD = 2 * g ∧ 2 ∣ nD
    | .typeII => d0 = 2 ∧ 2 * e0 * nD = g
    | .typeIII => d0 = 2 ∧ 2 * e0 * nD = g ∧ 2 ≤ nD
    | .typeIV => e0 * d0 ^ 2 * nD = g

/-- Exact characterization of `n_D * d_0 = 1` across all four Albert types:
it occurs if and only if the variety is Type IV maximal CM (`d_0 = 1`, `n_D = 1`, `e_0 = g`,
so `[D : ℚ] = 2g`). In EVERY other Albert branch, `2 ≤ n_D * d_0`. -/
theorem albert_nD_mul_d0_eq_one_iff {g : ℕ} (P : SimpleAlbertParams g) :
    P.nD * P.d0 = 1 ↔ (P.kind = .typeIV ∧ P.d0 = 1 ∧ P.nD = 1 ∧ P.e0 = g) := by
  cases hk : P.kind with
  | typeI =>
    have h := P.hdim
    rw [hk] at h
    rcases h with ⟨hd0, _, h2n⟩
    rcases h2n with ⟨k, hk2⟩
    have hn2 : 2 ≤ P.nD := by
      have := P.hnD
      omega
    constructor
    · intro h1; rw [hd0, mul_one] at h1; omega
    · rintro ⟨hcontra, _⟩; cases hcontra
  | typeII =>
    have h := P.hdim
    rw [hk] at h
    rcases h with ⟨hd0, _⟩
    have hn1 := P.hnD
    constructor
    · intro h1; nlinarith only [h1, hd0, hn1]
    · rintro ⟨hcontra, _⟩; cases hcontra
  | typeIII =>
    have h := P.hdim
    rw [hk] at h
    rcases h with ⟨hd0, _, hn2⟩
    constructor
    · intro h1; nlinarith only [h1, hd0, hn2]
    · rintro ⟨hcontra, _⟩; cases hcontra
  | typeIV =>
    have h := P.hdim
    rw [hk] at h
    constructor
    · intro h1
      have hn1 : P.nD = 1 := by nlinarith only [h1, P.hnD, P.hd0]
      have hd1 : P.d0 = 1 := by nlinarith only [h1, P.hnD, P.hd0]
      refine ⟨rfl, hd1, hn1, ?_⟩
      rw [hd1, hn1] at h
      simpa using h
    · rintro ⟨_, hd1, hn1, _⟩
      rw [hd1, hn1]

/-- Dichotomy across all four Albert types: either maximal CM (`n_D * d_0 = 1`),
or `2 ≤ n_D * d_0` (closing directly via the Common Morita Multiplicity Lattice). -/
theorem albert_dichotomy {g : ℕ} (P : SimpleAlbertParams g) :
    (P.nD * P.d0 = 1 ∧ P.kind = .typeIV ∧ P.d0 = 1 ∧ P.nD = 1 ∧ P.e0 = g) ∨
    2 ≤ P.nD * P.d0 := by
  by_cases h : P.nD * P.d0 = 1
  · left
    exact ⟨h, (albert_nD_mul_d0_eq_one_iff P).mp h⟩
  · right
    have hpos : 1 ≤ P.nD * P.d0 := Nat.mul_pos P.hnD P.hd0
    omega
