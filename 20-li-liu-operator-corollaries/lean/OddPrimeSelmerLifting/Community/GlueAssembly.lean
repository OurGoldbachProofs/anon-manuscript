import Conjectures.Erdos.Ms20OddprimeVelu3isogenyAndShortWindowNormalization
import OddPrimeSelmerLifting.Curves
import OddPrimeSelmerLifting.Window
import OddPrimeSelmerLifting.GenusZero.MovingWindow

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-!
Community glue assembly bridging the verified pure-Mathlib theorem
`Conjectures.Erdos.Ms20OddprimeVelu3isogenyAndShortWindowNormalization`
directly into `OddPrimeSelmerLifting.Curves`, `OddPrimeSelmerLifting.Window`,
and `OddPrimeSelmerLifting.GenusZero.MovingWindow`.
-/

noncomputable section
namespace OddPrimeSelmerLifting.Community

/-- Explicit Cohen–Pazuki / Vélu 3-isogeny package restated in terms of
`OddPrimeSelmerLifting.curve`, `OddPrimeSelmerLifting.xNum`, and
`OddPrimeSelmerLifting.yNum` over any field with `2 ≠ 0` and `3 ≠ 0`. -/
theorem velu_3isogeny_package (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (d₀ a b : K) (hd₀ : d₀ ≠ 0) (hb : b ≠ 0) (hdisc : 4 * d₀ * a ^ 3 - 27 * b ≠ 0) :
    letI := Classical.propDecidable
    let d₁ : K := -3 * d₀
    let b₁ : K := (27 * b - 4 * a ^ 3 * d₀) / 9
    let φx : K → K := fun x => OddPrimeSelmerLifting.xNum d₀ a b x / (3 * x ^ 2)
    let φy : K → K → K := fun x y => y * OddPrimeSelmerLifting.yNum d₀ a b x / x ^ 3
    let φhx : K → K := fun u => OddPrimeSelmerLifting.xNum d₁ a b₁ u / (27 * u ^ 2)
    let φhy : K → K → K := fun u v => v * OddPrimeSelmerLifting.yNum d₁ a b₁ u / (27 * u ^ 3)
    let pxN : Polynomial K :=
      Polynomial.C 3 * Polynomial.X ^ 3 +
      Polynomial.C (4 * d₀) *
        (Polynomial.C (a ^ 2) * Polynomial.X ^ 2 +
          Polynomial.C (3 * a * b) * Polynomial.X + Polynomial.C (3 * b ^ 2))
    let pxD : Polynomial K := Polynomial.C 3 * Polynomial.X ^ 2
    let pyF : Polynomial K :=
      Polynomial.X ^ 3 - Polynomial.C (4 * d₀ * b) * (Polynomial.C a * Polynomial.X + Polynomial.C (2 * b))
    let pyD : Polynomial K := Polynomial.X ^ 3
    let pxN' : Polynomial K :=
      Polynomial.C 3 * Polynomial.X ^ 3 +
      Polynomial.C (4 * d₁) *
        (Polynomial.C (a ^ 2) * Polynomial.X ^ 2 +
          Polynomial.C (3 * a * b₁) * Polynomial.X + Polynomial.C (3 * b₁ ^ 2))
    let pxD' : Polynomial K := Polynomial.C 27 * Polynomial.X ^ 2
    let pyF' : Polynomial K :=
      Polynomial.X ^ 3 - Polynomial.C (4 * d₁ * b₁) * (Polynomial.C a * Polynomial.X + Polynomial.C (2 * b₁))
    let pyD' : Polynomial K := Polynomial.C 27 * Polynomial.X ^ 3
    16 * d₀ ^ 2 * b ^ 3 * (4 * d₀ * a ^ 3 - 27 * b) ≠ 0 ∧
    16 * d₁ ^ 2 * b₁ ^ 3 * (4 * d₁ * a ^ 3 - 27 * b₁) =
      16 * d₀ ^ 2 * b * (4 * d₀ * a ^ 3 - 27 * b) ^ 3 ∧
    16 * d₁ ^ 2 * b₁ ^ 3 * (4 * d₁ * a ^ 3 - 27 * b₁) ≠ 0 ∧
    (∀ x y : K, OddPrimeSelmerLifting.curve d₀ a b x y → x ≠ 0 →
      OddPrimeSelmerLifting.curve d₁ a b₁ (φx x) (φy x y)) ∧
    (∀ u v : K, OddPrimeSelmerLifting.curve d₁ a b₁ u v → u ≠ 0 →
      OddPrimeSelmerLifting.curve d₀ a b (φhx u) (φhy u v)) ∧
    (Polynomial.derivative pxN * pxD - pxN * Polynomial.derivative pxD) * pyD =
      pxD ^ 2 * pyF ∧
    (Polynomial.derivative pxN' * pxD' - pxN' * Polynomial.derivative pxD') * pyD' =
      Polynomial.C 3 * pxD' ^ 2 * pyF' ∧
    (∃ c₁ c₂ : K, c₁ = 1 ∧ c₂ = 3 ∧ c₁ * c₂ = 3 ∧
      (∀ x y : K, x ≠ 0 →
        ((Polynomial.eval x (Polynomial.derivative pxN) * Polynomial.eval x pxD -
          Polynomial.eval x pxN * Polynomial.eval x (Polynomial.derivative pxD)) /
          (Polynomial.eval x pxD) ^ 2) * y = c₁ * φy x y) ∧
      (∀ u v : K, u ≠ 0 →
        ((Polynomial.eval u (Polynomial.derivative pxN') * Polynomial.eval u pxD' -
          Polynomial.eval u pxN' * Polynomial.eval u (Polynomial.derivative pxD')) /
          (Polynomial.eval u pxD') ^ 2) * v = c₂ * φhy u v)) ∧
    (∀ x y : K, OddPrimeSelmerLifting.curve d₀ a b x y → x ≠ 0 → y ≠ 0 →
      OddPrimeSelmerLifting.xNum d₀ a b x ≠ 0 →
      let lam2 : K := (3 * x ^ 2 + 2 * d₀ * a ^ 2 * x + 2 * d₀ * a * b) / (2 * y)
      let x2 : K := lam2 ^ 2 - d₀ * a ^ 2 - 2 * x
      let y2 : K := -(lam2 * (x2 - x) + y)
      x2 ≠ x ∧
      φx x ≠ 0 ∧
      let lam3 : K := (y2 - y) / (x2 - x)
      let x3 : K := lam3 ^ 2 - d₀ * a ^ 2 - x - x2
      let y3 : K := -(lam3 * (x3 - x) + y)
      OddPrimeSelmerLifting.curve d₀ a b x2 y2 ∧
      OddPrimeSelmerLifting.curve d₀ a b x3 y3 ∧
      φhx (φx x) = x3 ∧
      φhy (φx x) (φy x y) = y3) := by
  exact Conjectures.Erdos.Ms20OddprimeVelu3isogenyAndShortWindowNormalization.1
    K h2 h3 d₀ a b hd₀ hb hdisc

/-- Mordell specialization (`a = 0, b = p`) giving the complete Vélu 3-isogeny
pair and `[3]_E` composition on `y^2 = x^3 + D * p^2`. -/
theorem mordell_velu_3isogeny (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (D p : K) (hD : D ≠ 0) (hp : p ≠ 0) :
    let d₁ : K := -3 * D
    let b₁ : K := 3 * p
    let φx : K → K := fun x => OddPrimeSelmerLifting.xNum D 0 p x / (3 * x ^ 2)
    let φy : K → K → K := fun x y => y * OddPrimeSelmerLifting.yNum D 0 p x / x ^ 3
    let φhx : K → K := fun u => OddPrimeSelmerLifting.xNum d₁ 0 b₁ u / (27 * u ^ 2)
    let φhy : K → K → K := fun u v => v * OddPrimeSelmerLifting.yNum d₁ 0 b₁ u / (27 * u ^ 3)
    (∀ x y : K, OddPrimeSelmerLifting.curve D 0 p x y → x ≠ 0 →
      OddPrimeSelmerLifting.curve d₁ 0 b₁ (φx x) (φy x y)) ∧
    (∀ u v : K, OddPrimeSelmerLifting.curve d₁ 0 b₁ u v → u ≠ 0 →
      OddPrimeSelmerLifting.curve D 0 p (φhx u) (φhy u v)) ∧
    (∀ x y : K, OddPrimeSelmerLifting.curve D 0 p x y → x ≠ 0 → y ≠ 0 →
      OddPrimeSelmerLifting.xNum D 0 p x ≠ 0 →
      let lam2 : K := (3 * x ^ 2) / (2 * y)
      let x2 : K := lam2 ^ 2 - 2 * x
      let y2 : K := -(lam2 * (x2 - x) + y)
      x2 ≠ x ∧
      φx x ≠ 0 ∧
      let lam3 : K := (y2 - y) / (x2 - x)
      let x3 : K := lam3 ^ 2 - x - x2
      let y3 : K := -(lam3 * (x3 - x) + y)
      OddPrimeSelmerLifting.curve D 0 p x2 y2 ∧
      OddPrimeSelmerLifting.curve D 0 p x3 y3 ∧
      φhx (φx x) = x3 ∧
      φhy (φx x) (φy x y) = y3) := by
  have hdisc : 4 * D * (0 : K) ^ 3 - 27 * p ≠ 0 := by
    have h27 : (27 : K) ≠ 0 := by
      have h : (27 : K) = 3 ^ 3 := by norm_num
      rw [h]
      exact pow_ne_zero 3 h3
    simpa using mul_ne_zero (neg_ne_zero.mpr h27) hp
  have h := velu_3isogeny_package K h2 h3 D 0 p hD hp hdisc
  have hb₁ : 27 * p / 9 = 3 * p := by
    have h9 : (9 : K) ≠ 0 := by
      have e : (9 : K) = 3 ^ 2 := by norm_num
      rw [e]
      exact pow_ne_zero 2 h3
    field_simp [h9]
    ring
  have hb₁_full : (27 * p - 4 * (0 : K) ^ 3 * D) / 9 = 3 * p := by simpa using hb₁
  refine ⟨?_, ?_, ?_⟩
  · simpa [hb₁, hb₁_full] using h.2.2.2.1
  · simpa [hb₁, hb₁_full] using h.2.2.2.2.1
  · intro x y hE hx hy hxN
    simpa [hb₁, hb₁_full] using h.2.2.2.2.2.2.2.2 x y hE hx hy hxN

theorem factorial_and_degree_bound (N : ℕ) (hN : 2 ≤ N) (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ p ∣ N) :
    Nat.factorial S.card ≤ N ∧ 4 * 3 ^ (S.card + 2) ≤ N ^ 20 := by
  exact Conjectures.Erdos.Ms20OddprimeVelu3isogenyAndShortWindowNormalization.2.1 N hN S hS

theorem gm_normalized_error_le_100 (N n X : ℕ) (hN : 2 ≤ N) (hn1 : 1 ≤ n)
    (hn20 : n ≤ N ^ 20) (hX : 4 ≤ X)
    (hsize : (2000 * (n : ℝ)) ^ 2 * (Real.log (2 * (N : ℝ) * (X : ℝ))) ^ 4 ≤ (X : ℝ)) :
    let B : ℝ := Real.log (2 * (N : ℝ) * (X : ℝ))
    Real.sqrt (X : ℝ) *
      ((B / (2 * Real.pi) + 2) * (n : ℝ) * (Real.log (N : ℝ) + Real.log (n : ℝ)) +
        (B ^ 2 / (8 * Real.pi) + 2) * (n : ℝ)) +
      (n : ℝ) * (Real.sqrt (X : ℝ) * Real.log (X : ℝ) + Real.log (N : ℝ)) ≤
      100 * (n : ℝ) * Real.sqrt (X : ℝ) * B ^ 2 := by
  exact Conjectures.Erdos.Ms20OddprimeVelu3isogenyAndShortWindowNormalization.2.2.1
    N n X hN hn1 hn20 hX hsize

/-- Convert the Grenié–Molteni Theorem 1.1 normalized prime-power error bound
(plus unnormalized prime-power and ramified-prime deletion) directly into
`OddPrimeSelmerLifting.ChebotarevShortWindow` with explicit constant `H = 100 * n`. -/
theorem chebotarev_short_window_of_gm (ζ : ℂ → ℂ) (C : ℕ → Prop) (ψ : ℝ → ℝ)
    (N n X : ℕ) (δ : ℝ) (hN : 2 ≤ N) (hn1 : 1 ≤ n) (hn20 : n ≤ N ^ 20) (hX : 4 ≤ X)
    (hδ : 1 / (n : ℝ) ≤ δ)
    (hsize : (2000 * (n : ℝ)) ^ 2 * (Real.log (2 * (N : ℝ) * (X : ℝ))) ^ 4 ≤ (X : ℝ))
    (hgm : ∀ t ∈ Set.Icc ((X : ℝ) / 2) (X : ℝ),
      let B : ℝ := Real.log (2 * (N : ℝ) * (X : ℝ))
      |(1 / δ) * ψ t - t| ≤
        Real.sqrt (X : ℝ) *
          ((B / (2 * Real.pi) + 2) * (n : ℝ) * (Real.log (N : ℝ) + Real.log (n : ℝ)) +
            (B ^ 2 / (8 * Real.pi) + 2) * (n : ℝ)))
    (hdel : ∀ t ∈ Set.Icc ((X : ℝ) / 2) (X : ℝ),
      0 ≤ ψ t - OddPrimeSelmerLifting.classMass C t ∧
      ψ t - OddPrimeSelmerLifting.classMass C t ≤
        Real.sqrt (X : ℝ) * Real.log (X : ℝ) + Real.log (N : ℝ)) :
    OddPrimeSelmerLifting.ChebotarevShortWindow ζ C (1 / δ) (N : ℝ) (X : ℝ) (100 * (n : ℝ)) := by
  intro _ t ht
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hinv_le : 1 / δ ≤ (n : ℝ) := by
    rw [div_le_iff₀ hδ_pos]
    have hmul := mul_le_mul_of_nonneg_left hδ hn_pos.le
    field_simp [hn_pos.ne'] at hmul
    linarith
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hsqrt_nn : 0 ≤ Real.sqrt (X : ℝ) := Real.sqrt_nonneg _
  have hnorm := gm_normalized_error_le_100 N n X hN hn1 hn20 hX hsize
  have h1 := hgm t ht
  obtain ⟨h2l, h2u⟩ := hdel t ht
  have hdiff_eq : (1 / δ) * OddPrimeSelmerLifting.classMass C t - t =
      ((1 / δ) * ψ t - t) - (1 / δ) * (ψ t - OddPrimeSelmerLifting.classMass C t) := by ring
  have htri : |(1 / δ) * OddPrimeSelmerLifting.classMass C t - t| ≤
      |(1 / δ) * ψ t - t| + (1 / δ) * (ψ t - OddPrimeSelmerLifting.classMass C t) := by
    rw [hdiff_eq]
    calc
      |((1 / δ) * ψ t - t) - (1 / δ) * (ψ t - OddPrimeSelmerLifting.classMass C t)|
        ≤ |(1 / δ) * ψ t - t| + |(1 / δ) * (ψ t - OddPrimeSelmerLifting.classMass C t)| :=
          abs_sub _ _
      _ = |(1 / δ) * ψ t - t| + (1 / δ) * (ψ t - OddPrimeSelmerLifting.classMass C t) := by
          rw [abs_of_nonneg (mul_nonneg (by positivity) h2l)]
  have hterm2 : (1 / δ) * (ψ t - OddPrimeSelmerLifting.classMass C t) ≤
      (n : ℝ) * (Real.sqrt (X : ℝ) * Real.log (X : ℝ) + Real.log (N : ℝ)) := by
    exact (mul_le_mul_of_nonneg_left h2u (by positivity)).trans
      (mul_le_mul_of_nonneg_right hinv_le (by positivity))
  linarith [htri, h1, hterm2, hnorm]

/-- Explicit closed-form `N₀(η)` threshold directly producing a prime in `(X/2, X]`
via `OddPrimeSelmerLifting.short_prime`. -/
theorem short_prime_of_explicit_eta_cutoff (ζ : ℂ → ℂ) (C : ℕ → Prop) (scale : ℝ)
    (η : ℝ) (hη : 0 < η) :
    let M : ℕ := Nat.ceil (Real.exp (4 * Real.log 3 / η))
    let Cη : ℝ := 2 * (72000 : ℝ) ^ 2 * (3 : ℝ) ^ (2 * M) * (16 * (2 + η) / η) ^ 4
    let N₀ : ℕ := max 8 (max (Nat.ceil ((4 : ℝ) ^ (1 / η))) (Nat.ceil (Cη ^ (4 / η))))
    ∀ (N : ℕ), N₀ ≤ N →
      ∀ (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p ∧ p ∣ N) →
        ∀ (X : ℕ), Nat.floor ((N : ℝ) ^ η) ≤ X →
          let n : ℕ := 4 * 3 ^ (S.card + 2)
          OddPrimeSelmerLifting.GRH ζ →
          OddPrimeSelmerLifting.ChebotarevShortWindow ζ C scale (N : ℝ) (X : ℝ) (100 * (n : ℝ)) →
          4 ≤ X ∧
          ∃ p : ℕ, Nat.Prime p ∧ C p ∧ (X : ℝ) / 2 < (p : ℝ) ∧ (p : ℝ) ≤ (X : ℝ) := by
  intro M Cη N₀ N hN S hS X hX n rh est
  obtain ⟨hX4, hsize⟩ :=
    Conjectures.Erdos.Ms20OddprimeVelu3isogenyAndShortWindowNormalization.2.2.2
      η hη N hN S hS X hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    change (0 : ℝ) < ((4 * 3 ^ (S.card + 2) : ℕ) : ℝ)
    positivity
  have hlog_pos : 0 < Real.log (2 * (N : ℝ) * (X : ℝ)) := by
    apply Real.log_pos
    have hN8 : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_trans (le_max_left 8 _) hN)
    have hX4r : (4 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX4
    nlinarith
  have hstrict : (4 * (100 * (n : ℝ))) ^ 2 * Real.log (2 * (N : ℝ) * (X : ℝ)) ^ 4 < (X : ℝ) := by
    have hcoeff : (4 * (100 * (n : ℝ))) ^ 2 < (2000 * (n : ℝ)) ^ 2 := by
      nlinarith [sq_pos_of_pos hn_pos]
    have hlt := mul_lt_mul_of_pos_right hcoeff (pow_pos hlog_pos 4)
    exact lt_of_lt_of_le hlt hsize
  exact ⟨hX4, OddPrimeSelmerLifting.short_prime rh est hXpos hstrict⟩

/-- Directly plug the explicit `N₀(η)` cutoff into `OddPrimeSelmerLifting.GenusZero.moving_short`. -/
theorem moving_short_of_explicit_eta_cutoff
    {G : Type} [Group G] {F : ℕ → G} {good : ℕ → Prop}
    {c d U C R full rank sha phiSha : ℕ → ℕ} {sign : ℕ → ℤ}
    {ζ : ℂ → ℂ} {s : ℝ} {r : ℕ} {τ : ℤ} {g : G}
    (η : ℝ) (hη : 0 < η) :
    let M : ℕ := Nat.ceil (Real.exp (4 * Real.log 3 / η))
    let Cη : ℝ := 2 * (72000 : ℝ) ^ 2 * (3 : ℝ) ^ (2 * M) * (16 * (2 + η) / η) ^ 4
    let N₀ : ℕ := max 8 (max (Nat.ceil ((4 : ℝ) ^ (1 / η))) (Nat.ceil (Cη ^ (4 / η))))
    ∀ (N : ℕ), N₀ ≤ N →
      ∀ (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p ∧ p ∣ N) →
        ∀ (X : ℕ), Nat.floor ((N : ℝ) ^ η) ≤ X →
          let n : ℕ := 4 * 3 ^ (S.card + 2)
          OddPrimeSelmerLifting.GenusZero.OnClass good F g (fun p => d p + R p = U p + C p) →
          OddPrimeSelmerLifting.GenusZero.OnClass good F g (fun p => (c p : ℤ) - d p = τ) →
          OddPrimeSelmerLifting.GenusZero.OnClass good F g
            (fun p => U p + C p ≤ R p + (if τ < 0 then r else 0)) →
          (τ = r ∨ τ = -(r : ℤ)) →
          r ≤ 1 →
          (∀ p, Nat.Prime p → good p → OddPrimeSelmerLifting.CasselsTate (c p) (d p) 0 0 0 (full p)) →
          (∀ p, Nat.Prime p → good p → OddPrimeSelmerLifting.Kummer 0 (full p) (rank p) (sha p) (phiSha p)) →
          (∀ p, Nat.Prime p → good p → r = 1 → OddPrimeSelmerLifting.FiniteShaParity (sha p)) →
          (∀ p, Nat.Prime p → good p → OddPrimeSelmerLifting.SignLaw 0 0 (c p) (d p) (sign p)) →
          OddPrimeSelmerLifting.GRH ζ →
          OddPrimeSelmerLifting.ChebotarevShortWindow ζ
            (OddPrimeSelmerLifting.primeClass good F g) s (N : ℝ) (X : ℝ) (100 * (n : ℝ)) →
          (∃ p : ℕ, p.Prime ∧ OddPrimeSelmerLifting.primeClass good F g p ∧
            (X : ℝ) / 2 < (p : ℝ) ∧ (p : ℝ) ≤ (X : ℝ)) ∧
          OddPrimeSelmerLifting.GenusZero.OnClass good F g
            (fun p => c p + d p = r ∧ full p = r ∧ rank p = r ∧
              sha p = 0 ∧ phiSha p = 0 ∧ sign p = (-1 : ℤ) ^ r) := by
  intro M Cη N₀ N hN S hS X hX n k ratio bound index hr ct kum par sgn rh est
  obtain ⟨hX4, hsize⟩ :=
    Conjectures.Erdos.Ms20OddprimeVelu3isogenyAndShortWindowNormalization.2.2.2
      η hη N hN S hS X hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    change (0 : ℝ) < ((4 * 3 ^ (S.card + 2) : ℕ) : ℝ)
    positivity
  have hlog_pos : 0 < Real.log (2 * (N : ℝ) * (X : ℝ)) := by
    apply Real.log_pos
    have hN8 : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_trans (le_max_left 8 _) hN)
    have hX4r : (4 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX4
    nlinarith
  have hstrict : (4 * (100 * (n : ℝ))) ^ 2 * Real.log (2 * (N : ℝ) * (X : ℝ)) ^ 4 < (X : ℝ) := by
    have hcoeff : (4 * (100 * (n : ℝ))) ^ 2 < (2000 * (n : ℝ)) ^ 2 := by
      nlinarith [sq_pos_of_pos hn_pos]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hcoeff (pow_pos hlog_pos 4)) hsize
  exact OddPrimeSelmerLifting.GenusZero.moving_short
    k ratio bound index hr ct kum par sgn rh est hXpos hstrict

end OddPrimeSelmerLifting.Community
