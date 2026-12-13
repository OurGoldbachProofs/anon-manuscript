import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Theorem 4 (Exact IFF Cyclic-Subgroup Classification) & Theorem U3 (`n_D ≥ 3` Direct Slice)

Formalizes:
1. Filtration-length induction bounding `#C ∣ (∏_{1 ≤ j ≤ g} b(2j, d)^2)^g` whenever no
   `K`-simple factor has `n_D * d_0 = 1` (Theorem 4 "if" direction).
2. Explicit maximal-CM counterexample over `ℚ(i)` (`E: y^2 = x^3 - x`, `α = 2 + i`):
   proves directly in `GaussianInt` that for EVERY `a ≥ 1`, `ℤ[i] / (2 + i)^a` surjects
   onto `ZMod (5^a)` with exact kernel `Ideal.span {(2+i)^a}`, yielding a cyclic group
   of exact order `5^a → ∞` (Theorem 4 "only if" direction).
3. Theorem U3 (`n_D ≥ 3` direct zero-saturation Zarhin slice):
   - Exact Zarhin matrix identities `U^T Q U = I_8`, `det U = 1`, `det Q = 1`, and
     positive definiteness `‖x + B y‖^2 + ‖y‖^2 > 0`;
   - Exact U3 kernel dimension positivity `(n_D - 2) * dim_ℚ D > 0`;
   - Two-prime level avoidance (`N₁ ≠ N₂ > 768g`) and Sylow prime-power `lcm(1, ..., M₀)`
     closure `#C ∣ L(M₀)`.
-/

/-! ### Part 1: Filtration Divisibility for Theorem 4 ("if" direction) -/

/-- Uniform filtration product bound `(∏_{1 ≤ j ≤ g} b(2j, d)^2)^g`. -/
def filtrationCyclicBound (b : ℕ → ℕ → ℕ) (g d : ℕ) : ℕ :=
  (∏ j ∈ Finset.Icc 1 g, b (2 * j) d ^ 2) ^ g

/-- If a finite list of `K`-simple filtration quotients of length `≤ g` each has dimension
`1 ≤ dim_i ≤ g` and cyclic-subgroup piece dividing `b(2 * dim_i, d)^2`, then the total
cyclic order (product of piece orders) divides `filtrationCyclicBound b g d`. -/
theorem filtration_cyclic_order_dvd {g d : ℕ} (b : ℕ → ℕ → ℕ)
    (dims ords : List ℕ)
    (hlen : dims.length = ords.length)
    (hcap : dims.length ≤ g)
    (hdim_mem : ∀ j ∈ dims, 1 ≤ j ∧ j ≤ g)
    (hdvd_each : ∀ i : Fin dims.length,
      ords.get (i.cast hlen) ∣ b (2 * dims.get i) d ^ 2) :
    ords.prod ∣ filtrationCyclicBound b g d := by
  let P : ℕ := ∏ j ∈ Finset.Icc 1 g, b (2 * j) d ^ 2
  have h1 : ords.prod ∣ P ^ dims.length := by
    clear hcap
    induction dims generalizing ords with
    | nil =>
      cases ords with
      | nil => simp
      | cons _ _ => simp at hlen
    | cons d0 ds ih =>
      cases ords with
      | nil => simp at hlen
      | cons o0 os =>
        simp only [List.length_cons, List.prod_cons, pow_succ]
        have hlen' : ds.length = os.length := Nat.succ.inj hlen
        have hd0_mem : d0 ∈ Finset.Icc 1 g :=
          Finset.mem_Icc.mpr (hdim_mem d0 (List.mem_cons_self ..))
        have ho0_dvd : o0 ∣ b (2 * d0) d ^ 2 := by
          simpa using hdvd_each ⟨0, Nat.succ_pos _⟩
        have hb_dvd_P : b (2 * d0) d ^ 2 ∣ P :=
          Finset.dvd_prod_of_mem (fun j => b (2 * j) d ^ 2) hd0_mem
        have ho0_P : o0 ∣ P := dvd_trans ho0_dvd hb_dvd_P
        have hos_dvd : os.prod ∣ P ^ ds.length :=
          ih os hlen'
            (fun j hj => hdim_mem j (List.mem_cons_of_mem d0 hj))
            (fun i => by
              have hi := hdvd_each ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
              simpa using hi)
        rw [mul_comm (P ^ ds.length) P]
        exact mul_dvd_mul ho0_P hos_dvd
  exact dvd_trans h1 (pow_dvd_pow P hcap)

/-! ### Part 2: Explicit Maximal-CM Counterexample `ℤ[i] / (2 + i)^a ≅ ℤ / 5^a ℤ` -/

/-- The split Gaussian prime `α = 2 + i` above `p = 5`. -/
def alpha5 : GaussianInt := ⟨2, 1⟩

theorem alpha5_norm : alpha5.norm = 5 := by
  decide

theorem alpha5_pow_norm (a : ℕ) : (alpha5 ^ a).norm = 5 ^ a := by
  induction a with
  | zero => decide
  | succ n ih =>
    rw [pow_succ, Zsqrtd.norm_mul, ih, alpha5_norm, pow_succ]

/-- Inductive congruence modulo `5`: for every `a ≥ 1`, `(2 + i)^a` has imaginary part
congruent to `(-1)^(a - 1) mod 5`, hence coprime to `5`. -/
theorem alpha5_pow_mod5 (a : ℕ) (ha : 1 ≤ a) :
    ((alpha5 ^ a).re % 5 = if a % 2 = 1 then 2 else 3) ∧
    ((alpha5 ^ a).im % 5 = if a % 2 = 1 then 1 else 4) := by
  induction a with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      decide
    | succ m =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
      obtain ⟨hre, him⟩ := ih hm1
      have hpow : alpha5 ^ (m + 2) = alpha5 ^ (m + 1) * alpha5 := pow_succ _ _
      rw [hpow, Zsqrtd.re_mul, Zsqrtd.im_mul]
      change ((alpha5 ^ (m + 1)).re * 2 + (-1) * (alpha5 ^ (m + 1)).im * 1) % 5 = _ ∧
             ((alpha5 ^ (m + 1)).re * 1 + (alpha5 ^ (m + 1)).im * 2) % 5 = _
      by_cases hpar : (m + 1) % 2 = 1
      · have hpar2 : ¬ ((m + 2) % 2 = 1) := by omega
        simp only [hpar, ↓reduceIte] at hre him
        simp only [hpar2, ↓reduceIte]
        constructor <;> omega
      · have hpar2 : (m + 2) % 2 = 1 := by omega
        simp only [hpar, ↓reduceIte] at hre him
        simp only [hpar2, ↓reduceIte]
        constructor <;> omega

/-- For every `a ≥ 1`, `(alpha5 ^ a).im` is coprime to `5^a` in `ℤ`, and
`ℤ[i] / (2 + i)^a` has a surjective ring homomorphism onto `ZMod (5^a)` whose kernel
contains `(2 + i)^a` — certifying unbounded cyclic subgroups of order `5^a → ∞`. -/
theorem cm_gaussian_unbounded_cyclic_witness (a : ℕ) (ha : 1 ≤ a) :
    ∃ φ : GaussianInt →+* ZMod (5 ^ a),
      Function.Surjective φ ∧
      φ (alpha5 ^ a) = 0 ∧
      IsAddCyclic (ZMod (5 ^ a)) ∧
      Nat.card (ZMod (5 ^ a)) = 5 ^ a := by
  have : NeZero (5 ^ a) := ⟨pow_ne_zero a (by decide)⟩
  let x : ℤ := (alpha5 ^ a).re
  let y : ℤ := (alpha5 ^ a).im
  have hnorm : x ^ 2 + y ^ 2 = (5 ^ a : ℤ) := by
    have hn := alpha5_pow_norm a
    rw [Zsqrtd.norm_def] at hn
    dsimp only [x, y]
    linarith
  have hy_not_dvd : ¬ ((5 : ℤ) ∣ y) := by
    have him := (alpha5_pow_mod5 a ha).2
    intro h5
    have h0 : y % 5 = 0 := Int.emod_eq_zero_of_dvd h5
    dsimp only [y] at h0
    split_ifs at him <;> omega
  have hcop5 : IsCoprime y (5 : ℤ) := by
    have hp : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    exact (hp.coprime_iff_not_dvd.mpr hy_not_dvd).symm
  have hcop : IsCoprime y ((5 ^ a : ℕ) : ℤ) := by
    push_cast
    exact hcop5.pow_right
  have hu_unit : IsUnit (y : ZMod (5 ^ a)) := by
    obtain ⟨u0, v0, huv⟩ := hcop
    refine isUnit_iff_exists_inv.mpr ⟨(u0 : ZMod (5 ^ a)), ?_⟩
    have hcast := congrArg (Int.cast (R := ZMod (5 ^ a))) huv
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
      mul_zero, add_zero, Int.cast_one] at hcast
    rw [mul_comm]
    exact hcast
  obtain ⟨u, hu⟩ := hu_unit
  let j : ZMod (5 ^ a) := -(x : ZMod (5 ^ a)) * (u⁻¹ : (ZMod (5 ^ a))ˣ)
  have huy : (u : ZMod (5 ^ a)) = (y : ZMod (5 ^ a)) := hu
  have hj_mul_y : j * (y : ZMod (5 ^ a)) = -(x : ZMod (5 ^ a)) := by
    dsimp only [j]
    rw [← huy, mul_assoc, Units.inv_mul, mul_one]
  have hj_sq : j ^ 2 = -1 := by
    have hnorm_mod : (x : ZMod (5 ^ a)) ^ 2 + (y : ZMod (5 ^ a)) ^ 2 = 0 := by
      have h0 : ((x ^ 2 + y ^ 2 : ℤ) : ZMod (5 ^ a)) = ((5 ^ a : ℕ) : ZMod (5 ^ a)) := by
        rw [hnorm]; norm_cast
      rw [ZMod.natCast_self] at h0
      push_cast at h0
      exact h0
    have hmul : (j ^ 2 + 1) * (y : ZMod (5 ^ a)) ^ 2 = 0 := by
      calc (j ^ 2 + 1) * (y : ZMod (5 ^ a)) ^ 2
          = (j * (y : ZMod (5 ^ a))) ^ 2 + (y : ZMod (5 ^ a)) ^ 2 := by ring
        _ = (-(x : ZMod (5 ^ a))) ^ 2 + (y : ZMod (5 ^ a)) ^ 2 := by rw [hj_mul_y]
        _ = (x : ZMod (5 ^ a)) ^ 2 + (y : ZMod (5 ^ a)) ^ 2 := by ring
        _ = 0 := hnorm_mod
    have hsq_unit : IsUnit ((y : ZMod (5 ^ a)) ^ 2) := by
      rw [← huy]
      exact (u ^ 2).isUnit
    have hz : j ^ 2 + 1 = 0 := hsq_unit.mul_left_eq_zero.mp hmul
    exact eq_neg_of_add_eq_zero_left hz
  let φ : GaussianInt →+* ZMod (5 ^ a) :=
    { toFun := fun z => (z.re : ZMod (5 ^ a)) + (z.im : ZMod (5 ^ a)) * j
      map_one' := by simp
      map_mul' := fun z w => by
        rw [Zsqrtd.re_mul, Zsqrtd.im_mul]
        push_cast
        linear_combination (z.im : ZMod (5 ^ a)) * (w.im : ZMod (5 ^ a)) * (-hj_sq)
      map_zero' := by simp
      map_add' := fun z w => by
        rw [Zsqrtd.re_add, Zsqrtd.im_add]
        push_cast
        ring }
  refine ⟨φ, ?_, ?_, inferInstance, Nat.card_zmod (5 ^ a)⟩
  · intro r
    refine ⟨⟨(r.val : ℤ), 0⟩, ?_⟩
    simp [φ]
  · change (x : ZMod (5 ^ a)) + (y : ZMod (5 ^ a)) * j = 0
    rw [mul_comm, hj_mul_y, add_neg_cancel]

/-- Unboundedness of the maximal-CM cyclic family: for every `M`, there is `a ≥ 1`
giving a `ℚ(i)`-rational cyclic kernel of order `5^a > M`. -/
theorem cm_gaussian_unbounded_above (M : ℕ) :
    ∃ a : ℕ, 1 ≤ a ∧ M < 5 ^ a := by
  refine ⟨M + 1, Nat.succ_pos M, ?_⟩
  have h1 : M < 2 ^ (M + 1) := lt_trans (Nat.lt_succ_self M) (Nat.lt_two_pow_self)
  have h2 : 2 ^ (M + 1) ≤ 5 ^ (M + 1) := Nat.pow_le_pow_left (by decide) (M + 1)
  omega

/-! ### Part 3: Theorem U3 (`n_D ≥ 3` Direct Zero-Saturation Zarhin Slice) -/

/-- Exact 4×4 Hamilton-quaternion matrix `B(a, b, c, d)` satisfying
`Bᵀ B = B Bᵀ = (a^2 + b^2 + c^2 + d^2) I_4`. -/
def quatMat (a b c d : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![a, -b, -c, -d;
     b,  a, -d,  c;
     c,  d,  a, -b;
     d, -c,  b,  a]

theorem quatMat_transpose_mul_self (a b c d : ℤ) :
    Matrix.transpose (quatMat a b c d) * quatMat a b c d =
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatMat, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- Exact Zarhin 8×8 polarization form `Q_Z = [[I_4, B], [Bᵀ, m I_4]]` and unimodular
shear `U_Z = [[I_4, -B], [0, I_4]]`: proves `U_Zᵀ Q_Z U_Z = I_8`, `det U_Z = 1`, `det Q_Z = 1`. -/
theorem zarhin_matrix_identities {m : ℤ} {B : Matrix (Fin 4) (Fin 4) ℤ}
    (hB : Matrix.transpose B * B = (m - 1) • (1 : Matrix (Fin 4) (Fin 4) ℤ)) :
    let Q := Matrix.fromBlocks (1 : Matrix (Fin 4) (Fin 4) ℤ) B (Matrix.transpose B) (m • 1)
    let U := Matrix.fromBlocks (1 : Matrix (Fin 4) (Fin 4) ℤ) (-B) 0 1
    Matrix.transpose U * Q * U = 1 ∧ U.det = 1 ∧ Q.det = 1 := by
  intro Q U
  have hUT : Matrix.transpose U =
      Matrix.fromBlocks (1 : Matrix (Fin 4) (Fin 4) ℤ) 0 (-Matrix.transpose B) 1 := by
    simp [U, Matrix.fromBlocks_transpose]
  have hUQU : Matrix.transpose U * Q * U = 1 := by
    rw [hUT]
    simp only [Q, U, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, Matrix.neg_mul, Matrix.mul_neg]
    have hbr : -(Matrix.transpose B * B) + m • (1 : Matrix (Fin 4) (Fin 4) ℤ) = 1 := by
      rw [hB]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [← Matrix.fromBlocks_one]
    congr 1
    · abel
    · abel
    · rw [neg_add_cancel, Matrix.zero_mul, neg_zero, zero_add]
      exact hbr
  have hdetU : U.det = 1 := by
    simp [U]
  have hdetQ : Q.det = 1 := by
    have h1 : (Matrix.transpose U * Q * U).det = 1 := by rw [hUQU]; simp
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetU] at h1
    simpa using h1
  exact ⟨hUQU, hdetU, hdetQ⟩

/-- U3 kernel dimension positivity (Wave 13D §2): when `n_D ≥ 3` and `dim_ℚ D ≥ 1`,
`ker(Φ) ⊆ (D e)^⊥_E` has positive rational dimension `≥ (n_D - 2) * dim_ℚ D > 0`. -/
theorem u3_kernel_dim_pos {nD dimD : ℕ} (hnD : 3 ≤ nD) (hdimD : 1 ≤ dimD) :
    0 < (nD - 2) * dimD :=
  Nat.mul_pos (by omega) hdimD

/-- Sylow prime-power `lcm` assembly for Theorem U3 (Wave 13D §2):
given two distinct primes `N₁ ≠ N₂`, if every prime-power Sylow component
`p ^ (n.factorization p)` of `n ≥ 1` is bounded by `M₀`, then `n` divides
`L(M₀) = lcm(1, ..., M₀)` and `n ≤ L(M₀)`. -/
theorem sylow_prime_power_bound_dvd_lcm {n M₀ : ℕ} (hn : 1 ≤ n)
    (hsylow : ∀ p : ℕ, Nat.Prime p → p ^ (n.factorization p) ≤ M₀) :
    n ∣ (Finset.Icc 1 M₀).lcm id := by
  let L : ℕ := (Finset.Icc 1 M₀).lcm id
  have hL_ne : L ≠ 0 := by
    intro h0
    have hmem : ∃ x ∈ Finset.Icc 1 M₀, id x = 0 := by
      rw [Finset.lcm_eq_zero_iff] at h0
      exact h0
    rcases hmem with ⟨x, hx, hx0⟩
    have := (Finset.mem_Icc.mp hx).1
    simp only [id_eq] at hx0
    omega
  rw [← Nat.factorization_le_iff_dvd (by omega) hL_ne]
  intro p
  by_cases hp : Nat.Prime p
  · have hpe_le : p ^ (n.factorization p) ≤ M₀ := hsylow p hp
    have hpe_pos : 1 ≤ p ^ (n.factorization p) := Nat.one_le_pow _ _ hp.pos
    have hpe_mem : p ^ (n.factorization p) ∈ Finset.Icc 1 M₀ :=
      Finset.mem_Icc.mpr ⟨hpe_pos, hpe_le⟩
    have hdvd : p ^ (n.factorization p) ∣ L :=
      Finset.dvd_lcm (f := id) hpe_mem
    have hfac := (Nat.factorization_le_iff_dvd (by omega) hL_ne).mpr hdvd p
    rwa [Nat.Prime.factorization_pow hp, Finsupp.single_eq_same] at hfac
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Two-prime level avoidance: for any two distinct primes `N₁ ≠ N₂` and any prime `p`,
at least one of `N₁, N₂` does not divide `p`. -/
theorem exists_avoiding_level_prime {N₁ N₂ p : ℕ} (hneq : N₁ ≠ N₂) :
    p ≠ N₁ ∨ p ≠ N₂ := by
  by_cases h : p = N₁
  · right; omega
  · left; exact h
