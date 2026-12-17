import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Exact harvested statement definitions for the 6 completed community tasks
(`L-erdos-ms19-*`) for the 1D Morton–Silverman and field-uniform dynamical Lang
formalization (`MortonSilverman1D`).

Each `Prop` definition below is character-for-character identical to the
corresponding harvested theorem in `MortonSilverman1D.Community.Harvested.*`
(`import Mathlib` / Mathlib submodules only, zero `open`).
-/

namespace MortonSilverman1D.Community

noncomputable section

/-- Task 01 (`L-erdos-ms19-segre-height-ramification-and-vojta-product-reduction`):
Segre tensor primitivity and height additivity, ramified different counting transfer,
and 1/2-slope Vojta product reduction to `VojtaProductInput`. -/
def Task01Stmt : Prop :=
  (∀ (m : ℕ) (u v : Fin m → ℤ),
    1 ≤ m →
    (∀ i : Fin m, Int.gcd (u i) (v i) = 1) →
    let segre : (Fin m → Bool) → ℤ := fun eps =>
      Finset.univ.prod (fun i : Fin m => if eps i then u i else v i)
    let supPair : Fin m → ℕ := fun i => max (u i).natAbs (v i).natAbs
    (∀ p : ℕ, p.Prime → ∃ eps : Fin m → Bool, ¬ ((p : ℤ) ∣ segre eps)) ∧
    Real.log ((((Finset.univ : Finset (Fin m → Bool)).sup
      (fun eps => (segre eps).natAbs) : ℕ) : ℝ)) =
      (Finset.univ : Finset (Fin m)).sum (fun i => Real.log ((supPair i : ℕ) : ℝ))) ∧
  (∀ (dF r : ℕ) (V : Finset ℕ) (q : ℕ → ℕ) (W : ℕ → Finset ℕ)
     (e f delta : ℕ → ℕ → ℕ),
    1 ≤ dF → 1 ≤ r →
    (∀ v ∈ V, 2 ≤ q v) →
    (∀ v ∈ V,
      (∀ w ∈ W v, 1 ≤ e v w ∧ 1 ≤ f v w ∧ e v w - 1 ≤ delta v w) ∧
      (W v).sum (fun w => e v w * f v w) = r) →
    let dE : ℕ := r * dF
    (1 / (dF : ℝ)) * V.sum (fun v => Real.log (q v : ℝ)) -
      (1 / (dE : ℝ)) * V.sum (fun v =>
        (W v).sum (fun w => (f v w : ℝ) * Real.log (q v : ℝ))) ≤
      (1 / (dE : ℝ)) * V.sum (fun v =>
        (W v).sum (fun w => (delta v w : ℝ) * (f v w : ℝ) * Real.log (q v : ℝ)))) ∧
  (∀ (K : Type) [Field K] [CharZero K] (β : ℕ → Type)
     (degree : ∀ m, β m → ℕ) (coord : ∀ m, β m → Fin m → K)
     (height : ∀ m, β m → Fin m → ℝ) (disc unionCount : ∀ m, β m → ℝ),
    (∀ m D : ℕ, 1 ≤ m → 1 ≤ D → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, ∃ Z : Set (MvPolynomial (Fin m) ℚ), (∃ G ∈ Z, G ≠ 0) ∧
        ∀ x : β m, degree m x ≤ D → (∃ G ∈ Z, MvPolynomial.aeval (coord m x) G ≠ 0) →
          (Finset.univ.sum (fun i : Fin m => height m x i)) ≤
            disc m x + unionCount m x + ε * (Finset.univ.sum (fun i : Fin m => height m x i)) + C) →
    ∀ m D : ℕ, 1 ≤ m → 1 ≤ D →
      ∃ C : ℝ, 0 < C ∧ ∃ G : MvPolynomial (Fin m) ℚ, G ≠ 0 ∧
        ∀ x : β m, degree m x ≤ D → MvPolynomial.aeval (coord m x) G ≠ 0 →
          (1 / 2 : ℝ) * (Finset.univ.sum (fun i : Fin m => height m x i)) ≤
            disc m x + unionCount m x + C)

/-- Named alias for `Task01Stmt`. -/
abbrev CommunitySegreHeightRamificationAndVojtaProductReductionStmt : Prop := Task01Stmt

/-- Task 02 (`L-erdos-ms19-sylvester-resultant-bezout-and-canonical-height`):
Sylvester resultant elimination, projective Weil height comparison, bad-prime sum,
and canonical height telescope to `SylvesterBadPrimeAndHeightInput`. -/
def Task02Stmt : Prop :=
  (∀ (d : ℕ) (a b : ℕ → ℤ) (u v : ℤ),
    2 ≤ d →
    let F0 : ℤ → ℤ → ℤ := fun x y =>
      (Finset.range (d + 1)).sum (fun j => a j * x ^ (d - j) * y ^ j)
    let F1 : ℤ → ℤ → ℤ := fun x y =>
      (Finset.range (d + 1)).sum (fun j => b j * x ^ (d - j) * y ^ j)
    let sylv : Matrix (Fin (2 * d)) (Fin (2 * d)) ℤ := fun r c =>
      if r.val < d then
        if r.val ≤ c.val ∧ c.val ≤ r.val + d then a (c.val - r.val) else 0
      else
        if r.val - d ≤ c.val ∧ c.val ≤ r.val - d + d then b (c.val - (r.val - d)) else 0
    let res : ℤ := Matrix.det sylv
    res ≠ 0 → Int.gcd u v = 1 →
    let M : ℕ := (Finset.range (d + 1)).sup (fun j => max (a j).natAbs (b j).natAbs)
    let H_ab : ℝ := 1 + Real.log (M : ℝ)
    let R_d : ℝ := 2 * (d : ℝ) + Real.log (Nat.factorial (2 * d) : ℝ)
    let g : ℕ := Int.gcd (F0 u v) (F1 u v)
    let h_in : ℝ := Real.log ((max u.natAbs v.natAbs : ℕ) : ℝ)
    let h_out : ℝ := Real.log ((max ((F0 u v).natAbs / g) ((F1 u v).natAbs / g) : ℕ) : ℝ)
    g ∣ res.natAbs ∧
    |h_out - (d : ℝ) * h_in| ≤ R_d * H_ab ∧
    (res.natAbs.primeFactors).sum (fun p => Real.log (p : ℝ)) ≤ R_d * H_ab) ∧
  (∀ (ι α : Type) (deg : ι → ℕ) (H : ι → ℝ) (bad : ι → Finset α → ℝ)
     (h canonical : ι → α → ℝ) (f : ι → α → α),
    (∀ i : ι, 2 ≤ deg i →
      let d : ℕ := deg i
      let R : ℝ := 2 * (d : ℝ) + Real.log (Nat.factorial (2 * d) : ℝ)
      1 ≤ H i ∧
      (∀ x : α, |h i (f i x) - (d : ℝ) * h i x| ≤ R * H i) ∧
      (∀ x : α, Filter.Tendsto (fun n : ℕ => h i (((f i)^[n]) x) / ((d : ℝ) ^ n))
        Filter.atTop (nhds (canonical i x))) ∧
      (∀ T : Finset α, bad i T ≤ 2 * (d : ℝ) * (H i - 1) + Real.log (Nat.factorial (2 * d) : ℝ))) →
    ∀ d : ℕ, 2 ≤ d →
      let R : ℝ := 2 * (d : ℝ) + Real.log (Nat.factorial (2 * d) : ℝ)
      let A : ℝ := R / ((d : ℝ) - 1)
      0 < A ∧ 0 < R ∧ ∀ i : ι, deg i = d →
        (∀ P : α, |h i P - canonical i P| ≤ A * H i) ∧
        (∀ T : Finset α, bad i T ≤ R * H i))

/-- Named alias for `Task02Stmt`. -/
abbrev CommunitySylvesterResultantBezoutAndCanonicalHeightStmt : Prop := Task02Stmt

/-- Task 03 (`L-erdos-ms19-mahler-vandermonde-discriminant-and-northcott-count`):
Hyperplane-separating integer grid, Mahler–Vandermonde discriminant bound,
Northcott root count, and reduction to `NonGrowingFieldDiscriminantInput`. -/
def Task03Stmt : Prop :=
  (∀ (s D : ℕ) (P : Finset (Fin s → ℚ)),
    1 ≤ s → 1 ≤ D → P.card ≤ D ^ 2 →
    (∀ v ∈ P, ∃ i : Fin s, v i ≠ 0) →
    ∃ c : Fin s → Fin (D ^ 2 + 1),
      ∀ v ∈ P, (Finset.univ : Finset (Fin s)).sum (fun i => v i * ((c i).val : ℚ)) ≠ 0) ∧
  (∀ (e a0 : ℕ) (theta : Fin e → ℂ),
    2 ≤ e → 1 ≤ a0 →
    ((a0 : ℝ) ^ (2 * (e - 1))) * (‖Matrix.det (Matrix.vandermonde theta)‖ ^ 2) ≤
      ((2 : ℝ) ^ (e * (e - 1))) *
        (((a0 : ℝ) * (Finset.univ : Finset (Fin e)).prod
          (fun i => max (1 : ℝ) ‖theta i‖)) ^ (2 * (e - 1)))) ∧
  (∀ (D U : ℕ) (S : Finset ℂ),
    1 ≤ D →
    (∀ z ∈ S, ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ D ∧
      (∀ k : ℕ, (P.coeff k).natAbs ≤ U) ∧ Polynomial.aeval z P = 0) →
    S.card ≤ D * (2 * U + 1) ^ (D + 1)) ∧
  (∀ (ι α : Type) (degree : ι → ℕ) (H : ι → ℝ) (h : ι → α → ℝ) (disc : ι → Finset α → ℝ),
    (∀ i : ι, 1 ≤ H i) →
    (∀ D : ℕ, 1 ≤ D → ∀ b : ℝ, 1 ≤ b → ∀ i : ι, degree i ≤ D →
      ∀ T : Finset α, (∀ x ∈ T, h i x ≤ b * H i) → ∃ t : ℝ, 0 ≤ t ∧
        t ≤ (D : ℝ) * (b * H i + 2 * Real.log ((D : ℝ) + 1)) + Real.log ((D : ℝ) + 1) ∧
        disc i T ≤ ((D : ℝ) - 1) * (Real.log 2 + 2 * ((D : ℝ) + 1) * t)) →
    (∀ (D : ℕ) (L : ℝ) (U : ℕ), 1 ≤ D → 0 ≤ L →
      ((2 : ℝ) ^ D) * Real.exp ((D : ℝ) * L) < (U : ℝ) → ∀ i : ι, degree i ≤ D →
      ∀ S : Finset α, (∀ x ∈ S, h i x ≤ L) →
        Nonempty (S ↪ Option ((Fin (D + 1) → Fin (2 * U + 1)) × Fin D))) →
    ∀ D : ℕ, 1 ≤ D → ∀ b : ℝ, 1 ≤ b →
      let L : ℝ := (D : ℝ) * (b + 2 * Real.log ((D : ℝ) + 1)) + Real.log ((D : ℝ) + 1)
      let C : ℝ := ((D : ℝ) - 1) * (Real.log 2 + 2 * ((D : ℝ) + 1) * L)
      0 ≤ C ∧
      (∀ i : ι, degree i ≤ D → ∀ T : Finset α, (∀ x ∈ T, h i x ≤ b * H i) →
        disc i T ≤ C * H i) ∧
      (∀ H0 : ℝ, 1 ≤ H0 →
        let U : ℕ := ⌈((2 : ℝ) ^ D) * Real.exp ((D : ℝ) * b * H0)⌉₊ + 1
        let N : ℕ := 1 + D * (2 * U + 1) ^ (D + 1)
        ∀ i : ι, degree i ≤ D →
        ∀ S : Finset α, (∀ x ∈ S, h i x ≤ b * H0) → S.card ≤ N))

/-- Named alias for `Task03Stmt`. -/
abbrev CommunityMahlerVandermondeDiscriminantAndNorthcottCountStmt : Prop := Task03Stmt

/-- Task 04 (`L-erdos-ms19-baker-homogeneous-iterate-basis-and-collision-det`):
Baker Prop. 2.6 arbitrary-field homogeneous iterate basis linear independence
and collision determinant reduction to `BakerIterationDeterminantInput`. -/
def Task04Stmt : Prop :=
  (∀ (K : Type) [Field K] (d k : ℕ) (F0 F1 : MvPolynomial (Fin 2) K),
    2 ≤ d → 1 ≤ k →
    F0.IsHomogeneous d → F1.IsHomogeneous d →
    MvPolynomial.X (0 : Fin 2) ^ (2 * d - 1) ∈
      Ideal.span ({F0, F1} : Set (MvPolynomial (Fin 2) K)) →
    MvPolynomial.X (1 : Fin 2) ^ (2 * d - 1) ∈
      Ideal.span ({F0, F1} : Set (MvPolynomial (Fin 2) K)) →
    let iterPair : ℕ → Fin 2 → MvPolynomial (Fin 2) K :=
      fun n => Nat.rec (fun c : Fin 2 => MvPolynomial.X c)
        (fun _ prev c => MvPolynomial.bind₁ prev (if c.val = 0 then F0 else F1)) n
    let basis : (Fin k → Fin d) → MvPolynomial (Fin 2) K :=
      fun j => (Finset.univ : Finset (Fin k)).prod (fun i =>
        (iterPair i.val 0) ^ (j i).val * (iterPair i.val 1) ^ (d - 1 - (j i).val))
    (∀ j : Fin k → Fin d, (basis j).IsHomogeneous (d ^ k - 1)) ∧
    LinearIndependent K basis) ∧
  (∀ (α : Type) (d : ℕ) (A H : ℝ) (canonical : α → ℝ) (T : Finset α)
     (e : α → α → ℝ) (good : ℕ → Prop) [DecidablePred good]
     (basisVal : ℕ → ℕ → ℤ) (J : ℕ → Finset α → ℕ → ℝ) (row : α → ℕ → ℝ),
    2 ≤ d →
    (∀ x ∈ T, ∀ i : ℕ, row x i ≤ ((d : ℝ) ^ i) * canonical x + A * H) →
    (∀ k : ℕ, 1 ≤ k → ∀ Q : Finset α, Q ⊆ T → Q.card = d ^ k →
      (∀ w : ℕ, 0 ≤ J k Q w ∧ (good w → basisVal k w = 0)) ∧
      ∃ (W : Finset ℕ) (weight : ℕ → ℝ) (arch : ℝ),
        (∀ w : ℕ, 0 ≤ weight w) ∧
        - Real.log (Nat.factorial (d ^ k) : ℝ) ≤ arch ∧
        Q.sum (fun x => Q.sum (fun y => e x y)) =
          2 * (W.filter good).sum (fun w => weight w * J k Q w) ∧
        W.sum (fun w => weight w * J k Q w) + arch =
          ((d : ℝ) - 1) * Q.sum (fun x => (Finset.range k).sum (fun i => row x i))) →
    ∀ k : ℕ, 1 ≤ k → ∀ b : ℝ, 0 ≤ b →
      ∀ Q : Finset α, Q ⊆ T → Q.card = d ^ k → (∀ x ∈ Q, canonical x ≤ b * H) →
        (∀ w : ℕ, 0 ≤ J k Q w ∧ (good w → basisVal k w = 0)) ∧
        let q : ℕ := d ^ k
        Q.sum (fun x => Q.sum (fun y => e x y)) ≤
          2 * ((q : ℝ) * ((q : ℝ) - 1) * b * H +
            (q : ℝ) * ((d : ℝ) - 1) * (k : ℝ) * A * H + Real.log (Nat.factorial q : ℝ)))

/-- Named alias for `Task04Stmt`. -/
abbrev CommunityBakerHomogeneousIterateBasisAndCollisionDetStmt : Prop := Task04Stmt

/-- Task 05 (`L-erdos-ms19-rational-frame-minor-interpolation-height`):
Rational `(2d+1)`-point interpolation 1D kernel, signed maximal minors recovery,
and coefficient height bound reduction to `MinorHeightInterpolationInput`. -/
def Task05Stmt : Prop :=
  (∀ (d : ℕ) (a b : ℕ → ℤ) (u v w z : Fin (2 * d + 1) → ℤ),
    1 ≤ d →
    let F0_Q : MvPolynomial (Fin 2) ℚ :=
      (Finset.range (d + 1)).sum (fun j =>
        MvPolynomial.C ((a j : ℤ) : ℚ) *
          MvPolynomial.X (0 : Fin 2) ^ (d - j) * MvPolynomial.X (1 : Fin 2) ^ j)
    let F1_Q : MvPolynomial (Fin 2) ℚ :=
      (Finset.range (d + 1)).sum (fun j =>
        MvPolynomial.C ((b j : ℤ) : ℚ) *
          MvPolynomial.X (0 : Fin 2) ^ (d - j) * MvPolynomial.X (1 : Fin 2) ^ j)
    MvPolynomial.X (0 : Fin 2) ^ (2 * d - 1) ∈
      Ideal.span ({F0_Q, F1_Q} : Set (MvPolynomial (Fin 2) ℚ)) →
    MvPolynomial.X (1 : Fin 2) ^ (2 * d - 1) ∈
      Ideal.span ({F0_Q, F1_Q} : Set (MvPolynomial (Fin 2) ℚ)) →
    (∀ p : ℕ, p.Prime → ∃ j ∈ Finset.range (d + 1), ¬ ((p : ℤ) ∣ a j) ∨ ¬ ((p : ℤ) ∣ b j)) →
    (∀ i i' : Fin (2 * d + 1), i ≠ i' → u i * v i' - v i * u i' ≠ 0) →
    (∀ i : Fin (2 * d + 1), w i ≠ 0 ∨ z i ≠ 0) →
    (∀ i : Fin (2 * d + 1),
      z i * ((Finset.range (d + 1)).sum (fun j => a j * (u i) ^ (d - j) * (v i) ^ j)) -
      w i * ((Finset.range (d + 1)).sum (fun j => b j * (u i) ^ (d - j) * (v i) ^ j)) = 0) →
    let M_int : Matrix (Fin (2 * d + 1)) (Fin (2 * d + 2)) ℤ := fun i col =>
      if col.val ≤ d then
        z i * (u i) ^ (d - col.val) * (v i) ^ col.val
      else
        - w i * (u i) ^ (d - (col.val - (d + 1))) * (v i) ^ (col.val - (d + 1))
    let minor : Fin (2 * d + 2) → ℤ := fun col =>
      ((-1 : ℤ) ^ col.val) * Matrix.det (M_int.submatrix id col.succAbove)
    let M_ab : ℕ := (Finset.range (d + 1)).sup (fun j => max (a j).natAbs (b j).natAbs)
    (∃ m0 : ℤ, m0 ≠ 0 ∧ ∀ col : Fin (2 * d + 2),
      minor col = m0 * (if col.val ≤ d then a col.val else b (col.val - (d + 1)))) ∧
    Real.log (M_ab : ℝ) ≤
      (Finset.univ : Finset (Fin (2 * d + 1))).sum (fun i =>
        (d : ℝ) * Real.log ((max (u i).natAbs (v i).natAbs : ℕ) : ℝ) +
          Real.log ((max (w i).natAbs (z i).natAbs : ℕ) : ℝ)) +
      Real.log (Nat.factorial (2 * d + 1) : ℝ)) ∧
  (∀ (α : Type) (d : ℕ) (H : ℝ) (f : α → α) (h : α → ℝ),
    (∀ S : Finset α, S.card = 2 * d + 1 →
      ∃ (W : Finset ℕ) (coeff loss : ℕ → ℝ) (row : ℕ → α → ℝ),
        H - 1 ≤ W.sum coeff ∧
        W.sum loss ≤ 1 ∧
        (∀ w ∈ W, coeff w ≤ S.sum (fun x => row w x) +
          loss w * Real.log (Nat.factorial (2 * d + 1) : ℝ)) ∧
        (∀ x ∈ S, W.sum (fun w => row w x) = (d : ℝ) * h x + h (f x))) →
    ∀ S : Finset α, S.card = 2 * d + 1 →
      H - 1 ≤ S.sum (fun x => (d : ℝ) * h x + h (f x)) + Real.log (Nat.factorial (2 * d + 1) : ℝ))

/-- Named alias for `Task05Stmt`. -/
abbrev CommunityRationalFrameMinorInterpolationHeightStmt : Prop := Task05Stmt

/-- Task 06 (`L-erdos-ms19-quadratic-half-height-horner-lattice-and-dynatomic`):
Quadratic `z^2 + c` preperiodic escape radius, non-monic partial-Horner order
integrality and determinant identity, and reduction to `QuadraticHalfHeightAndDynatomicInput`. -/
def Task06Stmt : Prop :=
  (∀ (c z : ℂ),
    (¬ Function.Injective (fun k : ℕ => ((fun w : ℂ => w ^ 2 + c)^[k]) z)) →
    ‖z‖ ≤ 2 * max (1 : ℝ) (‖c‖ ^ (1 / 2 : ℝ)) ∧
    ‖z ^ 2 + c‖ ≤ 2 * max (1 : ℝ) (‖c‖ ^ (1 / 2 : ℝ))) ∧
  (∀ (e : ℕ) (a : ℕ → ℤ) (theta : ℂ),
    2 ≤ e → a 0 ≠ 0 →
    (Finset.range (e + 1)).sum (fun s => ((a s : ℤ) : ℂ) * theta ^ (e - s)) = 0 →
    let u : Fin e → ℂ := fun i =>
      if i.val = 0 then 1
      else (Finset.range i.val).sum (fun s => ((a s : ℤ) : ℂ) * theta ^ (i.val - s))
    ∀ i : Fin e, IsIntegral ℤ (u i)) ∧
  (∀ (e : ℕ) (a : ℕ → ℂ) (vartheta : Fin e → ℂ),
    2 ≤ e →
    let u_poly : Fin e → ℂ → ℂ := fun i x =>
      if i.val = 0 then 1
      else (Finset.range i.val).sum (fun s => a s * x ^ (i.val - s))
    Matrix.det (Matrix.of (fun r i : Fin e => u_poly i (vartheta r))) =
      ((a 0) ^ (e - 1)) * Matrix.det (Matrix.vandermonde vartheta)) ∧
  (∀ (α : Type) (D : ℕ) (portrait : ℕ → ℕ → Set α) (disc hc : α → ℝ)
     (base : ℕ → ℝ) (slope : ℕ → ℕ → ℝ),
    1 ≤ D →
    (∃ L : ℝ, 0 ≤ L ∧ ∀ m n : ℕ, 1 ≤ n → ∀ x ∈ portrait m n, ∃ t : ℝ,
      t ≤ hc x / 2 + L ∧ disc x ≤ ((D : ℝ) - 1) * (2 * t + Real.log 2)) →
    (∀ n : ℕ, 1 ≤ n → slope 0 n = base n ∧ slope 1 n = base n ∧
      ∀ m : ℕ, 1 ≤ m → slope m n + 1 / 2 ≤ slope (m + 1) n) →
    (∀ m n : ℕ, 1 ≤ n → ∀ s : ℝ, 0 < s → s < slope m n →
      ∃ (C : ℝ) (E : Set α), E.Finite ∧ ∀ x ∈ portrait m n, x ∉ E →
        s * hc x ≤ disc x + C) →
    (∀ m n : ℕ, 1 ≤ n → ∀ L : ℝ, {x ∈ portrait m n | hc x ≤ L}.Finite) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m n : ℕ, 1 ≤ n →
      (∀ x ∈ portrait m n, disc x ≤ ((D : ℝ) - 1) * hc x + C) ∧
      base n + 1 / 2 * max 0 ((m : ℝ) - 1) ≤ slope m n ∧
      ((∀ x ∈ portrait m n, disc x ≤ ((D : ℝ) - 1) * hc x + C) →
        (D : ℝ) - 1 < slope m n → (portrait m n).Finite))

/-- Named alias for `Task06Stmt`. -/
abbrev CommunityQuadraticHalfHeightHornerLatticeAndDynatomicStmt : Prop := Task06Stmt

end
end MortonSilverman1D.Community
