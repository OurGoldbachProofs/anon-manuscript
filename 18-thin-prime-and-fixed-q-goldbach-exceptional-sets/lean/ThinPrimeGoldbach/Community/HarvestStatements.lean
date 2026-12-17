import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Exact harvested statement definitions for all 7 standalone pure-Mathlib
community-proved tasks integrated into Manuscript 18 (`ThinPrimeGoldbach`).

Each `Prop` definition matches the corresponding verbatim harvested theorem in
`lean/Harvested/Conjectures/Goldbach/Ms18*.lean` (`import Mathlib` only, zero `open`).
-/

namespace ThinPrimeGoldbach.Community

noncomputable section

/-- Task 01 (`L-goldbach-ms18-modp-bohr-lift-rank-and-convex-lattice-packing`, §17): Finite-rank Bohr lift freeness, mod-p rank-volume packing, and convex lattice AP extraction. -/
def CommunityMs18ModpBohrLiftRankAndConvexLatticePackingStmt : Prop :=
  (letI := Classical.propDecidable;
  (∀ (Γ : Type) (ξ : Γ → ℝ) (ε : ℝ),
    0 < ε → ε < (1 / 8 : ℝ) →
    let srem : ℝ → ℝ := fun t => t - ((round t : ℤ) : ℝ)
    let B : ℝ → Set ℤ := fun r => {z : ℤ | ∀ γ : Γ, |srem (ξ γ * (z : ℝ))| ≤ r}
    (B (1 / 8 : ℝ)).Finite →
    let L : ℤ → ℤ × (Γ → ℝ) := fun z => (z, fun γ => srem (ξ γ * (z : ℝ)))
    let Λ : Submodule ℤ (ℤ × (Γ → ℝ)) := Submodule.span ℤ (L '' B ε)
    (∃ d : ℕ, Nonempty (Λ ≃ₗ[ℤ] (Fin d → ℤ))) ∧
    (∀ (d : ℕ) (e : Λ ≃ₗ[ℤ] (Fin d → ℤ)),
      (∀ (p r : ℕ), p.Prime → r ≤ d →
        ((p : ℝ) + (r : ℝ) * ((p : ℝ) - 1)) * ε ≤ (1 / 8 : ℝ) →
        p ^ r * (B ε).ncard ≤ (B (1 / 8 : ℝ)).ncard) ∧
      (let ι : Λ → (Fin d → ℝ) := fun v i => ((e v i : ℤ) : ℝ)
       let Q : Set (Fin d → ℝ) :=
         convexHull ℝ (ι '' {v : Λ | (v : ℤ × (Γ → ℝ)) ∈ L '' B ε})
       let M : Set (Fin d → ℤ) := {m : Fin d → ℤ | (fun i => (m i : ℝ)) ∈ Q}
       let π : (Fin d → ℤ) → ℤ := fun m => (e.symm m : ℤ × (Γ → ℝ)).1
       Convex ℝ Q ∧
       (∀ x ∈ Q, -x ∈ Q) ∧
       Set.BijOn π M (B ε)))) ∧
  (∀ (d : ℕ) (Q : Set (Fin d → ℝ)),
    Convex ℝ Q →
    (∀ x ∈ Q, -x ∈ Q) →
    let M : Set (Fin d → ℤ) := {m : Fin d → ℤ | (fun i => (m i : ℝ)) ∈ Q}
    M.Finite →
    M.Nonempty →
    ({z : Fin d → ℤ | ∃ x ∈ M, ∃ y ∈ M, z = x + y}.ncard ≤ 5 ^ d * M.ncard) ∧
    (∀ n : ℕ, 1 ≤ n → (1 + 2 * n) ^ d < M.ncard →
      ∃ x : Fin d → ℤ, x ≠ 0 ∧ ∀ k : ℕ, k ≤ n → (k : ℤ) • x ∈ M)))

/-- Task 02 (`L-goldbach-ms18-ruelle-doubling-transfer-and-binary-weight-energy`, §24 & App. A.1): Binary popcount sumsets, doubling-map Ruelle transfer operator bracket, Perron–Frobenius cone sandwich, and binary-shell collision energy. -/
def CommunityMs18RuelleDoublingTransferAndBinaryWeightEnergyStmt : Prop :=
  (letI := Classical.propDecidable;
  let W : ℕ → ℝ → ℂ := fun n x =>
    (Finset.range n).sum (fun i =>
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((2 ^ i : ℕ) : ℝ) : ℂ) * (x : ℂ)))
  let Z : ℕ → ℝ → ℝ := fun n z =>
    intervalIntegral (fun x => Real.exp (z * (W n x).re)) (0 : ℝ) (1 : ℝ) MeasureTheory.volume
  let Lz : ℝ → (ℝ → ℝ) → (ℝ → ℝ) := fun z a x =>
    (1 / 2 : ℝ) *
      (Real.exp (z * Real.cos (2 * Real.pi * (x / 2))) * a (x / 2) +
       Real.exp (z * Real.cos (2 * Real.pi * ((x + 1) / 2))) * a ((x + 1) / 2))
  (∀ (n d s : ℕ) (A : Finset ℕ),
    1 ≤ s →
    (∀ a ∈ A, a < 2 ^ n ∧ (Nat.digits 2 a).sum ≤ d) →
    ((Fintype.piFinset (fun _ : Fin s => A)).image (fun f => Finset.univ.sum f)).card ≤
      (Finset.range (s * d + 1)).sum (fun j => Nat.choose (n + Nat.clog 2 s) j)) ∧
  (∀ (n : ℕ) (z : ℝ),
    0 ≤ z →
    (intervalIntegral (fun x => (Nat.iterate (Lz z) n (fun _ => (1 : ℝ))) x)
        (0 : ℝ) (1 : ℝ) MeasureTheory.volume = Z n z) ∧
    ((2 : ℝ) ^ (-(n : ℤ)) * Real.exp ((n : ℝ) * z - (2 * Real.pi ^ 2 / 3) * z) ≤ Z n z) ∧
    (Z n z ≤ (Real.cosh z) ^ n) ∧
    ((Real.cosh z) ^ n ≤ Real.exp ((n : ℝ) * z ^ 2 / 2))) ∧
  (∀ (n : ℕ) (z m_v M_v R E : ℝ) (v : ℝ → ℝ),
    Continuous v →
    (∀ x : ℝ, v (x + 1) = v x) →
    0 < m_v →
    (∀ x : ℝ, m_v ≤ v x ∧ v x ≤ M_v) →
    0 ≤ R - E →
    (∀ x : ℝ, (R - E) * v x ≤ Lz z v x ∧ Lz z v x ≤ (R + E) * v x) →
    (m_v / M_v) * (R - E) ^ n ≤ Z n z ∧ Z n z ≤ (M_v / m_v) * (R + E) ^ n) ∧
  (∀ (n m : ℕ) (z : ℝ),
    0 < z →
    intervalIntegral (fun x => ‖W n x‖ ^ (2 * m)) (0 : ℝ) (1 : ℝ) MeasureTheory.volume ≤
      Z n z * ((Nat.factorial m : ℝ) ^ 2) * (2 / z) ^ (2 * m)) ∧
  (∀ (n d s : ℕ),
    1 ≤ d → d ≤ n → 1 ≤ s →
    let D_nd : Finset ℕ :=
      ((Finset.range n).powersetCard d).image (fun J => J.sum (fun i => 2 ^ i))
    let E_s : ℕ :=
      ((Fintype.piFinset (fun _ : Fin s => D_nd) ×ˢ Fintype.piFinset (fun _ : Fin s => D_nd)).filter
        (fun p => Finset.univ.sum p.1 = Finset.univ.sum p.2)).card
    ((E_s : ℝ) / ((D_nd.card : ℝ) ^ (2 * s))) ≤
      (((n : ℝ) ^ d / (Nat.descFactorial n d : ℝ)) ^ (2 * s)) *
        ((n : ℝ) ^ (-(2 * s * d : ℤ))) *
        intervalIntegral (fun x => ‖W n x‖ ^ (2 * s * d)) (0 : ℝ) (1 : ℝ) MeasureTheory.volume))

/-- Task 03 (`L-goldbach-ms18-double-sieve-slot-duality-and-four-point-separation`, §19): One-slot and two-slot double-sieve LP strong duality, Droll upper bound, quadratic positivity lower bound, and explicit 4-point separation counterexample. -/
def CommunityMs18DoubleSieveSlotDualityAndFourPointSeparationStmt : Prop :=
  (letI := Classical.propDecidable;
  (∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] (π : Ω) (μ : Ω → ℝ) (V : Submodule ℝ (Ω → ℝ)),
    μ π = 1 →
    (∀ x : Ω, 0 < μ x) →
    (fun _ : Ω => (1 : ℝ)) ∈ V →
    let M : ℝ := Finset.univ.sum μ
    let P : Ω → ℝ := fun x => if x = π then 1 else 0
    let H : Ω × Ω → ℝ := fun p => if p.1 = π ∧ p.2 = π then 1 else 0
    let I : (Ω × Ω → ℝ) → ℝ := fun Φ =>
      Finset.univ.sum (fun x : Ω => Finset.univ.sum (fun y : Ω => μ x * μ y * Φ (x, y)))
    let r : ℝ := sInf {t : ℝ | ∃ v ∈ V, v π = 1 ∧
      t = (Finset.univ.erase π).sum (fun x => μ x * |v x|)}
    let T : Set (Ω × Ω → ℝ) := {Φ : Ω × Ω → ℝ |
      ∃ Φ1 Φ2 : Ω × Ω → ℝ,
        (∀ y : Ω, (fun x => Φ1 (x, y)) ∈ V) ∧
        (∀ x : Ω, (fun y => Φ2 (x, y)) ∈ V) ∧
        (∀ x y : Ω, Φ (x, y) = Φ1 (x, y) + Φ2 (x, y))}
    let BV : ℝ := sSup {t : ℝ | ∃ Φ ∈ T, (∀ x y : Ω, Φ (x, y) ≤ H (x, y)) ∧ t = I Φ}
    let DualFeas : Set (Ω × Ω → ℝ) := {Z : Ω × Ω → ℝ |
      (∀ x y : Ω, 0 ≤ Z (x, y)) ∧
      (∀ Φ ∈ T,
        Finset.univ.sum (fun x : Ω => Finset.univ.sum (fun y : Ω => Z (x, y) * Φ (x, y))) = I Φ)}
    (∀ δ : Ω → ℝ,
      (∀ v ∈ V, Finset.univ.sum (fun x : Ω => μ x * δ x * v x) = 0) →
      (∀ x : Ω, x ≠ π → |δ x| ≤ 1) →
      -δ π ≤ r) ∧
    (∃ δ : Ω → ℝ,
      (∀ v ∈ V, Finset.univ.sum (fun x : Ω => μ x * δ x * v x) = 0) ∧
      (∀ x : Ω, x ≠ π → |δ x| ≤ 1) ∧
      -δ π = r) ∧
    (∀ Z ∈ DualFeas, BV ≤ Z (π, π)) ∧
    (∃ Z ∈ DualFeas, (∀ x y : Ω, Z (x, y) = Z (y, x)) ∧ Z (π, π) = BV) ∧
    (BV ≤ max (0 : ℝ) (1 - r ^ 2)) ∧
    (∀ f ∈ V, f π = 1 →
      let g : Ω → ℝ := fun x => f x - P x
      let μg : ℝ := Finset.univ.sum (fun x : Ω => μ x * g x)
      let μg2 : ℝ := Finset.univ.sum (fun x : Ω => μ x * (g x) ^ 2)
      1 - (μg ^ 2 + M * μg2) ≤ BV ∧ (μg ^ 2 + M * μg2 < 1 → 0 < BV))) ∧
  (let μ4 : Fin 4 → ℝ := ![1, 1 / 5, 1 / 5, 18 / 5]
   let U4 : Fin 4 → ℝ := ![1, 1, 1, 1]
   let f4 : Fin 4 → ℝ := ![1, 2, -2, 0]
   let V4 : Submodule ℝ (Fin 4 → ℝ) := Submodule.span ℝ ({U4, f4} : Set (Fin 4 → ℝ))
   let H4 : Fin 4 × Fin 4 → ℝ := fun p => if p.1 = 0 ∧ p.2 = 0 then 1 else 0
   let I4 : (Fin 4 × Fin 4 → ℝ) → ℝ := fun Φ =>
     Finset.univ.sum (fun x : Fin 4 => Finset.univ.sum (fun y : Fin 4 => μ4 x * μ4 y * Φ (x, y)))
   let r4 : ℝ := sInf {t : ℝ | ∃ v ∈ V4, v 0 = 1 ∧
     t = (Finset.univ.erase (0 : Fin 4)).sum (fun x => μ4 x * |v x|)}
   let T4 : Set (Fin 4 × Fin 4 → ℝ) := {Φ : Fin 4 × Fin 4 → ℝ |
     ∃ Φ1 Φ2 : Fin 4 × Fin 4 → ℝ,
       (∀ y : Fin 4, (fun x => Φ1 (x, y)) ∈ V4) ∧
       (∀ x : Fin 4, (fun y => Φ2 (x, y)) ∈ V4) ∧
       (∀ x y : Fin 4, Φ (x, y) = Φ1 (x, y) + Φ2 (x, y))}
   let BV4 : ℝ := sSup {t : ℝ | ∃ Φ ∈ T4, (∀ x y : Fin 4, Φ (x, y) ≤ H4 (x, y)) ∧ t = I4 Φ}
   let Z4 : Fin 4 × Fin 4 → ℝ := fun p =>
     (![![0, 10, 0, 90],
        ![10, 0, 3, 7],
        ![0, 3, 1, 16],
        ![90, 7, 16, 247]] : Fin 4 → Fin 4 → ℝ) p.1 p.2 / 20
   (1 - r4 = (1 / 5 : ℝ)) ∧
   (0 < 1 - r4) ∧
   (∀ x y : Fin 4, 0 ≤ Z4 (x, y) ∧ Z4 (x, y) = Z4 (y, x)) ∧
   (Z4 (0, 0) = 0) ∧
   (∀ x : Fin 4, Finset.univ.sum (fun y : Fin 4 => Z4 (x, y) * U4 y) = 5 * μ4 x) ∧
   (∀ x : Fin 4, Finset.univ.sum (fun y : Fin 4 => Z4 (x, y) * f4 y) = μ4 x) ∧
   (BV4 = 0)))

/-- Task 04 (`L-goldbach-ms18-flat-model-parseval-barrier-and-char23-proxies`, §§9.1 & 9.3): Flat-model Parseval barrier, char-2 bilinear-graph and odd-char quadratic-character sharpness proxies, and F_q[T] truncated-Ramanujan prime-pair identity. -/
def CommunityMs18FlatModelParsevalBarrierAndChar23ProxiesStmt : Prop :=
  (letI := Classical.propDecidable;
  (∀ (G : Type) [AddCommGroup G] [Fintype G] (w : G → ℝ) (C N : ℝ),
    let X : ℝ := (Fintype.card G : ℝ)
    0 ≤ C → 0 ≤ N →
    (∀ g : G, 0 ≤ w g) →
    Finset.univ.sum w = X →
    (∀ ψ : AddChar G ℂ, ψ ≠ 1 →
      ‖Finset.univ.sum (fun g : G => (w g : ℂ) * ψ g)‖ ≤ C * Real.sqrt (N * X)) →
    (((Finset.univ.filter (fun t : G =>
        Finset.univ.sum (fun x : G => w x * w (t - x)) = 0)).card : ℕ) : ℝ) ≤
      C ^ 4 * N ^ 2) ∧
  (∀ (F : Type) [Field F] [Fintype F] [CharP F 2]
     (K : Type) [Field K] [Fintype K] [Algebra F K]
     (V : Type) [AddCommGroup V] [Module F V] [Fintype V]
     (L0 : K →ₗ[F] V),
    Function.Surjective L0 →
    let X : ℝ := (Fintype.card (K × K × V) : ℝ)
    let M : ℝ := (Fintype.card V : ℝ)
    let w : K × K × V → ℝ := fun p => if p.2.2 = L0 (p.1 * p.2.1) then M else 0
    (Finset.univ.sum w = X) ∧
    (∀ z : V, z ≠ 0 →
      Finset.univ.sum (fun p : K × K × V => w p * w ((0, 0, z) - p)) = 0) ∧
    (∀ ψ : AddChar (K × K × V) ℂ, ψ ≠ 1 →
      ((∀ z : V, ψ (0, 0, z) = 1) →
        Finset.univ.sum (fun p : K × K × V => (w p : ℂ) * ψ p) = 0) ∧
      ((∃ z : V, ψ (0, 0, z) ≠ 1) →
        ‖Finset.univ.sum (fun p : K × K × V => (w p : ℂ) * ψ p)‖ = Real.sqrt (X * M)))) ∧
  (∀ (K : Type) [Field K] [Fintype K] (V : Type) [AddCommGroup V] [Fintype V],
    Fintype.card K % 4 = 3 →
    let Q : ℝ := (Fintype.card K : ℝ)
    let M : ℝ := (Fintype.card V : ℝ)
    let X : ℝ := (Fintype.card (K × V) : ℝ)
    let w : K × V → ℝ := fun p =>
      if p.1 ≠ 0 ∧ IsSquare p.1 then (2 * Q) / (Q - 1) else 0
    (Finset.univ.sum w = X) ∧
    (∀ z : V,
      Finset.univ.sum (fun p : K × V => w p * w ((0, z) - p)) = 0) ∧
    (∀ ψ : AddChar (K × V) ℂ, ψ ≠ 1 →
      ((∃ z : V, ψ (0, z) ≠ 1) →
        Finset.univ.sum (fun p : K × V => (w p : ℂ) * ψ p) = 0) ∧
      ((∀ z : V, ψ (0, z) = 1) →
        ‖Finset.univ.sum (fun p : K × V => (w p : ℂ) * ψ p)‖ =
          (Q * Real.sqrt (Q + 1) / (Q - 1)) * M))) ∧
  (∀ (F : Type) [Field F] [Fintype F] (ψ : AddChar F ℂ),
    ψ ≠ 1 →
    ∀ (N b : ℕ) (P P' : Polynomial F) (w : Polynomial F → ℝ),
      1 ≤ b →
      P.Monic → P'.Monic →
      Irreducible P → Irreducible P' →
      P ≠ P' →
      P.natDegree = b → P'.natDegree = b →
      let q : ℕ := Fintype.card F
      let ofVec : ∀ d : ℕ, (Fin d → F) → Polynomial F := fun d c =>
        (Finset.univ : Finset (Fin d)).sum (fun i => Polynomial.C (c i) * Polynomial.X ^ (i : ℕ))
      let monicN : (Fin N → F) → Polynomial F := fun c => Polynomial.X ^ N + ofVec N c
      let X : ℝ := (Finset.univ : Finset (Fin N → F)).sum (fun c => w (monicN c))
      let hatW : ∀ (Q : Polynomial F), (Fin Q.natDegree → F) → ℂ := fun Q a =>
        (Finset.univ : Finset (Fin N → F)).sum (fun c =>
          (w (monicN c) : ℂ) *
            ψ (((ofVec Q.natDegree a * monicN c).modByMonic Q).coeff (Q.natDegree - 1)))
      let S_P : ℂ := ((Finset.univ : Finset (Fin P.natDegree → F)).filter
        (fun a => ofVec P.natDegree a ≠ 0)).sum (fun a => hatW P a)
      let S_Pp : ℂ := ((Finset.univ : Finset (Fin P'.natDegree → F)).filter
        (fun a => ofVec P'.natDegree a ≠ 0)).sum (fun a => hatW P' a)
      let S_PPp : ℂ := ((Finset.univ : Finset (Fin (P * P').natDegree → F)).filter
        (fun a => ¬ (P ∣ ofVec (P * P').natDegree a) ∧ ¬ (P' ∣ ofVec (P * P').natDegree a))).sum
        (fun a => hatW (P * P') a)
      (((q ^ (2 * b) : ℕ) : ℂ) *
        ((Finset.univ : Finset (Fin N → F)).filter (fun c => P * P' ∣ monicN c)).sum
          (fun c => (w (monicN c) : ℂ)) =
        (X : ℂ) + S_P + S_Pp + S_PPp) ∧
      ((∀ c : Fin N → F, 0 ≤ w (monicN c)) →
        0 ≤ ((X : ℂ) + S_P + S_Pp + S_PPp).re ∧
        (∀ E1 : ℝ,
          (∀ a : Fin P.natDegree → F, ofVec P.natDegree a ≠ 0 →
            ‖hatW P a - (-(X : ℂ) / (((q ^ b : ℕ) : ℂ) - 1))‖ ≤ E1) →
          (∀ a : Fin P'.natDegree → F, ofVec P'.natDegree a ≠ 0 →
            ‖hatW P' a - (-(X : ℂ) / (((q ^ b : ℕ) : ℂ) - 1))‖ ≤ E1) →
          X - 2 * (((q ^ b : ℕ) : ℝ) - 1) * E1 ≤ S_PPp.re))))

/-- Task 05 (`L-goldbach-ms18-composite-3d-poisson-and-kloosterman-correlation`, §18): Composite-modulus 3D Poisson summation identity and Kloosterman correlation structure. -/
def CommunityMs18Composite3dPoissonAndKloostermanCorrelationStmt : Prop :=
  (letI := Classical.propDecidable;
  let e_q : ℕ → ℤ → ℂ := fun q n =>
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) / (q : ℂ))
  let S_kloos : ℤ → ℤ → ℕ → ℂ := fun u v d =>
    ((Finset.range d).filter (fun x => Nat.Coprime x d)).sum (fun x =>
      e_q d (u * (x : ℤ) + v * ((ZMod.val ((x : ZMod d)⁻¹) : ℕ) : ℤ)))
  let C_q : ℕ → ℤ → ℤ → ℤ → ℤ → ℂ := fun q b k1 k2 k3 =>
    (Finset.range q).sum (fun x =>
      (Finset.range q).sum (fun y =>
        (Finset.range q).sum (fun z =>
          e_q q (b * (x : ℤ) * (y : ℤ) * (z : ℤ) +
            k1 * (x : ℤ) + k2 * (y : ℤ) + k3 * (z : ℤ)))))
  (∀ (u v : ℤ), S_kloos u v 1 = 1) ∧
  (∀ (q : ℕ) (b k1 k2 k3 : ℤ),
    1 ≤ q → Int.gcd b q = 1 →
    C_q q b k1 k2 k3 =
      (q : ℂ) *
        ((Nat.divisors q).filter (fun (g : ℕ) => (g : ℤ) ∣ k2 ∧ (g : ℤ) ∣ k3)).sum (fun (g : ℕ) =>
          (g : ℂ) *
            S_kloos k1
              (-((k2 / (g : ℤ)) * (k3 / (g : ℤ)) *
                ((ZMod.val ((b : ZMod (q / g))⁻¹) : ℕ) : ℤ)))
              (q / g))) ∧
  (∀ (q : ℕ) (b : ℤ) (k : Fin 3 → ℤ) (σ : Equiv.Perm (Fin 3)),
    1 ≤ q →
    C_q q b (k (σ 0)) (k (σ 1)) (k (σ 2)) = C_q q b (k 0) (k 1) (k 2)) ∧
  (∀ (q : ℕ) (b : ℤ),
    1 ≤ q →
    (Finset.range q).sum (fun k1 =>
      (Finset.range q).sum (fun k2 =>
        (Finset.range q).sum (fun k3 =>
          ‖C_q q b (k1 : ℤ) (k2 : ℤ) (k3 : ℤ)‖ ^ 2))) = (q : ℝ) ^ 6) ∧
  (∀ (q1 q2 : ℕ) (b k1 k2 k3 : ℤ),
    1 ≤ q1 → 1 ≤ q2 → Nat.Coprime q1 q2 →
    C_q (q1 * q2) b k1 k2 k3 =
      C_q q1 ((q2 : ℤ) ^ 2 * b) k1 k2 k3 * C_q q2 ((q1 : ℤ) ^ 2 * b) k1 k2 k3) ∧
  (∀ (q : ℕ) (f k1 k2 k3 k1' k2' k3' : ℤ),
    1 ≤ q →
    ((Finset.range q).filter (fun b => Nat.Coprime b q)).sum (fun b =>
      e_q q (f * (b : ℤ)) * C_q q (b : ℤ) k1 k2 k3 *
        starRingEnd ℂ (C_q q (b : ℤ) k1' k2' k3')) =
    ((q : ℂ) ^ 2) *
      ((Nat.divisors q).filter (fun (g : ℕ) => (g : ℤ) ∣ k2 ∧ (g : ℤ) ∣ k3)).sum (fun (g : ℕ) =>
        ((Nat.divisors q).filter (fun (g' : ℕ) => (g' : ℤ) ∣ k2' ∧ (g' : ℤ) ∣ k3')).sum (fun (g' : ℕ) =>
          (g : ℂ) * (g' : ℂ) *
            ((Finset.range (q / g)).filter (fun x => Nat.Coprime x (q / g))).sum (fun x =>
              ((Finset.range (q / g')).filter (fun y => Nat.Coprime y (q / g'))).sum (fun y =>
                e_q (q / g) (k1 * (x : ℤ)) *
                e_q (q / g') (-(k1' * (y : ℤ))) *
                S_kloos f
                  ((g' : ℤ) * ((k2' / (g' : ℤ)) * (k3' / (g' : ℤ))) *
                    ((ZMod.val ((y : ZMod (q / g'))⁻¹) : ℕ) : ℤ) -
                   (g : ℤ) * ((k2 / (g : ℤ)) * (k3 / (g : ℤ))) *
                    ((ZMod.val ((x : ZMod (q / g))⁻¹) : ℕ) : ℤ))
                  q))))) ∧
  (∀ (θ a b : ℝ),
    0 ≤ θ → θ < (1 / 4 : ℝ) → 0 ≤ a → 0 ≤ b →
    let obj : ℝ → ℝ := fun s =>
      min ((a - max (s - b) 0) / 4 - s * θ / 2) (((1 / 4 : ℝ) - θ) * s)
    let sstar : ℝ := min (a / (1 - 2 * θ)) ((a + b) / (2 - 2 * θ))
    let zstar : ℝ := ((1 / 4 : ℝ) - θ) * sstar
    0 ≤ sstar ∧
    obj sstar = zstar ∧
    (∀ s : ℝ, 0 ≤ s → obj s ≤ zstar) ∧
    (θ = (7 / 64 : ℝ) →
      sstar = min (32 * (a + b) / 57) (32 * a / 25) ∧
      zstar = min (3 * (a + b) / 38) (9 * a / 50)) ∧
    (θ = 0 → b = 0 → zstar = a / 8)))

/-- Task 06 (`L-goldbach-ms18-bose-chowla-bh-energy-and-affine-equidistribution`, §23.1): Finite-field Bose–Chowla B_h additive energy and affine equidistribution. -/
def CommunityMs18BoseChowlaBhEnergyAndAffineEquidistributionStmt : Prop :=
  (letI := Classical.propDecidable;
  (∀ (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]
     (h : ℕ) (θ : K) (g : Kˣ),
    2 ≤ h →
    Module.finrank F K = h →
    (minpoly F θ).natDegree = h →
    (∀ x : Kˣ, ∃ n : ℕ, g ^ n = x) →
    let q : ℕ := Fintype.card F
    (∃! d : F → ℕ, ∀ a : F, d a < q ^ h - 1 ∧ (g : K) ^ (d a) = θ + algebraMap F K a) ∧
    (∀ d : F → ℕ,
      (∀ a : F, d a < q ^ h - 1 ∧ (g : K) ^ (d a) = θ + algebraMap F K a) →
      Function.Injective d ∧
      (∀ (s : ℕ), 1 ≤ s → s ≤ h → ∀ (a b : Fin s → F),
        (Finset.univ.sum (fun i => d (a i))) % (q ^ h - 1) =
          (Finset.univ.sum (fun i => d (b i))) % (q ^ h - 1) →
        ∀ c : F,
          (Finset.univ.filter (fun i => a i = c)).card =
            (Finset.univ.filter (fun i => b i = c)).card) ∧
      (∀ (P : ℕ) [Fact (Nat.Prime P)],
        h * (q ^ h - 1) < P →
        ∀ (u : (ZMod P)ˣ) (v : ZMod P) (Y : ℤ),
          let t : F → ℤ := fun a =>
            Y + 2 * ((ZMod.val ((u : ZMod P) * (d a : ZMod P) + v) : ℕ) : ℤ)
          Function.Injective t ∧
          (∀ (s : ℕ), 1 ≤ s → s ≤ h →
            (∀ (a b : Fin s → F),
              Finset.univ.sum (fun i => t (a i)) = Finset.univ.sum (fun i => t (b i)) →
              ∀ c : F,
                (Finset.univ.filter (fun i => a i = c)).card =
                  (Finset.univ.filter (fun i => b i = c)).card) ∧
            (∀ A : Finset ℤ,
              (∀ x ∈ A, ∃ a : F, t a = x) →
              ((Fintype.piFinset (fun _ : Fin s => A) ×ˢ
                Fintype.piFinset (fun _ : Fin s => A)).filter
                (fun p => Finset.univ.sum p.1 = Finset.univ.sum p.2)).card ≤
                Nat.factorial s * A.card ^ s))))) ∧
  (∀ (P : ℕ) [Fact (Nat.Prime P)] (D : Finset (ZMod P)),
    let Ω : Finset ((ZMod P)ˣ × ZMod P) := Finset.univ
    let N : Finset (ZMod P) → (ZMod P)ˣ × ZMod P → ℕ := fun I uv =>
      (D.filter (fun x => (uv.1 : ZMod P) * x + uv.2 ∈ I)).card
    (∀ I : Finset (ZMod P),
      let M : ℝ := (D.card : ℝ)
      let K : ℝ := (I.card : ℝ)
      let p : ℝ := K / (P : ℝ)
      let mean : ℝ := (Ω.sum (fun uv => (N I uv : ℝ))) / (Ω.card : ℝ)
      let var : ℝ := (Ω.sum (fun uv => ((N I uv : ℝ) - mean) ^ 2)) / (Ω.card : ℝ)
      mean = M * p ∧
      var = M * p * (1 - p) * (((P : ℝ) - M) / ((P : ℝ) - 1)) ∧
      var ≤ M / 4) ∧
    (1 ≤ D.card →
      ∀ (b : ℕ) (Is : Fin b → Finset (ZMod P)),
        (b : ℝ) < 4 * Real.sqrt (D.card : ℝ) →
        ∃ uv : (ZMod P)ˣ × ZMod P, ∀ j : Fin b,
          |(N (Is j) uv : ℝ) - (D.card : ℝ) * ((Is j).card : ℝ) / (P : ℝ)| <
            (D.card : ℝ) ^ ((3 : ℝ) / 4))))

/-- Task 07 (`L-goldbach-ms18-fq-farey-ball-partition-hankel-rank-and-char2-poisson`, §§9.1, 10, 12.1–12.2): F_q[T] Farey ball partition, Hankel rank lower bound, and char-2-safe double Poisson identity. -/
def CommunityMs18FqFareyBallPartitionHankelRankAndChar2PoissonStmt : Prop :=
  (letI := Classical.propDecidable;
  ∀ (F : Type) [Field F] [Fintype F],
    let q : ℕ := Fintype.card F
    let ofVec : ∀ d : ℕ, (Fin d → F) → Polynomial F := fun d c =>
      (Finset.univ : Finset (Fin d)).sum (fun i => Polynomial.C (c i) * Polynomial.X ^ (i : ℕ))
    let laurentPrefix : ∀ N : ℕ, Polynomial F → Polynomial F → (Fin N → F) := fun _ a Q i =>
      (Polynomial.X * ((Polynomial.X ^ (i : ℕ) * a).modByMonic Q)).coeff Q.natDegree
    (∀ N : ℕ,
      let l0 : ℕ := N / 2
      (∀ α : Fin N → F,
        ∃! p : Polynomial F × Polynomial F × (Fin N → F),
          p.1.Monic ∧
          p.1.natDegree ≤ l0 ∧
          p.2.1.degree < p.1.degree ∧
          IsCoprime p.2.1 p.1 ∧
          (∀ i : Fin N, (i : ℕ) < min N (l0 + p.1.natDegree) → p.2.2 i = 0) ∧
          α = laurentPrefix N p.2.1 p.1 + p.2.2) ∧
      (let centers : Finset (Polynomial F × Polynomial F) :=
         ((Finset.range (l0 + 1)).biUnion (fun d =>
           ((Finset.univ : Finset (Fin d → F)) ×ˢ (Finset.univ : Finset (Fin d → F))).image
             (fun pq => (Polynomial.X ^ d + ofVec d pq.1, ofVec d pq.2)))).filter
           (fun p => IsCoprime p.2 p.1)
       centers.sum (fun p => q ^ (N - min N (l0 + p.1.natDegree))) = q ^ N)) ∧
    (∀ (N : ℕ), 1 ≤ N →
      let l0 : ℕ := N / 2
      ∀ (α β : Fin N → F) (Q a : Polynomial F),
        Q.Monic → Q.natDegree ≤ l0 → a.degree < Q.degree → IsCoprime a Q →
        (∀ i : Fin N, (i : ℕ) < min N (l0 + Q.natDegree) → β i = 0) →
        α = laurentPrefix N a Q + β →
        ∀ (logB : ℕ),
          (((∀ i : Fin N, β i = 0) ∧ logB = Q.natDegree) ∨
           (∃ idx : Fin N, β idx ≠ 0 ∧ (∀ j : Fin N, j < idx → β j = 0) ∧
             logB = Q.natDegree + (N - 1 - (idx : ℕ)))) →
          let αExt : ℕ → F := fun m => if hm : m < N then α ⟨m, hm⟩ else 0
          ∀ (n k : ℕ), (n = N ∨ n = N - 1) → k ≤ n →
            let H : Matrix (Fin (n - k)) (Fin (k + 1)) F :=
              Matrix.of (fun i j => αExt ((i : ℕ) + (j : ℕ)))
            min k (min (n - k) logB) ≤ Matrix.rank H) ∧
    (∀ (ψ : AddChar F ℂ), ψ ≠ 1 →
      ∀ (h u u_inv j1 j2 : Polynomial F),
        h.Monic → 1 ≤ h.natDegree → h ∣ (u * u_inv - 1) →
        let d : ℕ := h.natDegree
        let eh : Polynomial F → ℂ := fun f => ψ ((f.modByMonic h).coeff (d - 1))
        (Finset.univ : Finset (Fin d → F)).sum (fun v =>
          (Finset.univ : Finset (Fin d → F)).sum (fun w =>
            eh (u * ofVec d v * ofVec d w + j1 * ofVec d v + j2 * ofVec d w))) =
          ((q ^ d : ℕ) : ℂ) * eh (-(j1 * j2 * u_inv))) ∧
    (∀ (m : Fin 4 → Polynomial F) (M : Polynomial F) (ε : Fin 4 → F),
      (∀ i : Fin 4, (m i).Monic) →
      M.Monic →
      (∀ i : Fin 4, m i ∣ M) →
      (∀ D : Polynomial F, (∀ i : Fin 4, m i ∣ D) → M ∣ D) →
      (∀ i : Fin 4, ε i = 1 ∨ ε i = -1) →
      let d : Fin 4 → ℕ := fun i => (m i).natDegree
      let dM : ℕ := M.natDegree
      let cleared : (∀ i : Fin 4, Fin (d i) → F) → Polynomial F := fun k =>
        (Finset.univ : Finset (Fin 4)).sum (fun i =>
          Polynomial.C (ε i) * ofVec (d i) (k i) * (M / m i))
      let Φ : (∀ i : Fin 4, Fin (d i) → F) → (Fin dM → F) := fun k j =>
        ((cleared k).modByMonic M).coeff (j : ℕ)
      dM ≤ (Finset.univ : Finset (Fin 4)).sum d ∧
      (∀ k₁ k₂, Φ (k₁ + k₂) = Φ k₁ + Φ k₂) ∧
      (∀ (c : F) k, Φ (c • k) = c • Φ k) ∧
      (∀ k, Φ k = 0 ↔ M ∣ cleared k) ∧
      Function.Surjective Φ ∧
      ((Finset.univ : Finset (∀ i : Fin 4, Fin (d i) → F)).filter (fun k => Φ k = 0)).card =
        q ^ ((Finset.univ : Finset (Fin 4)).sum d - dM)))

abbrev Task01Stmt : Prop := CommunityMs18ModpBohrLiftRankAndConvexLatticePackingStmt
abbrev Task02Stmt : Prop := CommunityMs18RuelleDoublingTransferAndBinaryWeightEnergyStmt
abbrev Task03Stmt : Prop := CommunityMs18DoubleSieveSlotDualityAndFourPointSeparationStmt
abbrev Task04Stmt : Prop := CommunityMs18FlatModelParsevalBarrierAndChar23ProxiesStmt
abbrev Task05Stmt : Prop := CommunityMs18Composite3dPoissonAndKloostermanCorrelationStmt
abbrev Task06Stmt : Prop := CommunityMs18BoseChowlaBhEnergyAndAffineEquidistributionStmt
abbrev Task07Stmt : Prop := CommunityMs18FqFareyBallPartitionHankelRankAndChar2PoissonStmt

end
end ThinPrimeGoldbach.Community
