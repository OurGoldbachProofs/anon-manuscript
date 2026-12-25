import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-- Costs use the Hardy norm on the two boundary lines. The index runs
over the middle blocks after removing the two Sobolev factors. -/
structure StripData where
  L : ℝ
  S : ℝ
  a : ℝ
  Q : ℝ
  main : ℝ
  gram : ℝ
  diagonal : ℝ
  model : ℝ
  mass : ℝ
  C : ℝ
  offset : ℕ → ℝ
  block : ℕ → ℝ
  op : ℝ
  traceCost : ℝ

def ShiftedStripAnalyticInput (x : StripData) : Prop :=
  (1 / x.C ≤ x.Q ∧ x.Q ≤ x.C) ∧
  (x.gram - x.diagonal = -x.mass ∧ x.model = -x.main) ∧
  (∀ i, |x.block i| ≤ x.C * x.L^2 * Real.exp (-x.a * x.offset i)) ∧
  (∀ i, |x.block i| ≤ x.C * x.S * Real.exp ((1/2-x.a) * x.offset i)) ∧
  ∀ B : ℝ, x.S ≤ B → (∀ i, |x.block i| ≤ x.C * B) →
    let H := x.C * B * (1 + min x.L (1/2-x.a)⁻¹)
    x.op ≤ H ∧ x.traceCost ≤ x.L * H

/-- The two means are evaluated on units. The operators may act on
different Hilbert spaces before restriction. -/
structure ConductorData (H G : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] where
  N : ℕ
  α₂ : ℝ
  α : ℝ
  β : ℝ
  avg : ℕ → ℤ → ℤ → ℝ
  R : G →L[ℂ] H
  T : G →L[ℂ] G
  restricted : H →L[ℂ] H

def TwoConductorAnalyticInput {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (x : ConductorData H G) : Prop :=
  (∀ q ∈ ({x.N, 2*x.N} : Finset ℕ), ∀ n m : ℤ, IsCoprime n (q : ℤ) →
    IsCoprime m (q : ℤ) → x.avg q n m =
      (if (n-m) % (q:ℤ) = 0 then 1 else 0) - (if (n+m) % (q:ℤ) = 0 then 1 else 0)) ∧
  x.restricted = x.R.comp (x.T.comp (ContinuousLinearMap.adjoint x.R)) ∧
  ∀ B : ℝ, (∀ t : ℝ, (Real.exp (2*x.α*t) + Real.exp (2*x.β*t)) /
    (Real.exp (2*x.α₂*t) + Real.exp (2*x.β*t)) ≤ B) → ‖x.R‖^2 ≤ B

/-- Read the arrays as singular values, in the order original,
difference, shifted and shifted difference. -/
structure BetaData (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  L : ℝ
  S : ℝ
  c : ℝ
  C : ℝ
  U : Fin 4 → H →L[ℂ] H
  σ : Fin 4 → ℕ → ℝ
  density : Fin 4 → H → ℝ → ℂ

def BetaKernelAnalyticInput {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (x : BetaData H) : Prop :=
  (∀ i, IsSelfAdjoint (x.U i) ∧ Summable (x.σ i) ∧
    (∀ j, 0 ≤ x.σ i j ∧ x.σ i j ≤ ‖x.U i‖) ∧
    (∑' j, x.σ i j) ≤ x.C * ![x.L^2, x.L, x.S, x.S] i) ∧
  ‖x.U 0‖ ≤ x.C * x.L ∧
  x.c * x.L^3 ≤ ∑' j, x.σ 0 j ^ 2 ∧
  x.c * x.L ≤ ∑' j, x.σ 1 j ^ 2 ∧
  (∀ i h, x.U i h = 0 → x.density i h = 0) ∧
  ∀ i h, x.density i h = 0 → h = 0

/-- D is the derivative coordinate on the completed test space, H
the central subspace. The last two costs are in derivative coordinates. -/
structure CentralData (D H : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup H] [NormedSpace ℝ H] where
  riesz : D ≃L[ℝ] H
  S : ℝ
  C : ℝ
  mass : ℝ
  compression : ℝ
  d : ℝ
  V : ℝ
  hs : ℝ
  traceCost : ℝ
  level : ℕ → ℝ
  remainder : ℕ → ℝ

def CentralCompressionAnalyticInput {D H : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (x : CentralData D H) : Prop :=
  (‖x.riesz.toContinuousLinearMap‖ ≤ x.C ∧
    ‖x.riesz.symm.toContinuousLinearMap‖ ≤ x.C) ∧
  x.mass ≤ x.C * x.S ∧ x.compression ≤ x.C * (x.S + x.mass) ∧
  x.hs ≤ x.C * x.d ∧
  (∀ j, x.level j ≤ x.C * x.d) ∧
  (∀ j, x.remainder j ≤ x.C * (x.V / 2^j)) ∧
  ∀ j, x.traceCost ≤ (∑ i ∈ Finset.range j, x.level i) + x.remainder j

noncomputable def progressionMass (q c X : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 X with n % q = c % q, ArithmeticFunction.vonMangoldt n

noncomputable def muMoment (j n : ℕ) : ℝ :=
  (ArithmeticFunction.moebius n : ℝ) * (Real.log n)^j / n

def ShortDivisorAnalyticInput (C σ : ℝ) : Prop :=
  (∀ N q c l u : ℕ, 4 ≤ N → 1 ≤ q → q ≤ N → Nat.Coprime c q → l ≤ u → u ≤ N →
    |progressionMass q c u - progressionMass q c l -
      ((u : ℝ) - l) / Nat.totient q| ≤ C * Real.sqrt N * (Real.log N)^2) ∧
  ∀ j Y : ℕ, j ≤ 1 → 1 ≤ Y →
    ∃ t : ℝ, HasSum (fun n : ℕ => muMoment j (Y+1+n)) t ∧
      |t| ≤ C * (Y : ℝ)^(-σ)

/-- Index by the target N. The three intermediate matrices remove
low conductors, high ordinates and close pairs in that order. -/
structure TruncationData (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H] where
  K : ℕ → ℕ
  atom : ∀ n, Fin (K n) → H →L[ℝ] H
  full : ℕ → H →L[ℝ] H
  high : ℕ → H →L[ℝ] H
  band : ℕ → H →L[ℝ] H
  cut : ℕ → H →L[ℝ] H
  top : ℕ → ℝ
  primeTop : ℕ → ℝ
  S : ℕ → ℝ
  C : ℝ
  A : ℝ

def ZeroSumTruncationInput {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (x : TruncationData H) : Prop :=
  (∀ᶠ n in Filter.atTop, (4 ≤ n ∧ Even n) →
    ‖x.full n - ∑ i, x.atom n i‖ ≤ x.C * (Real.log n)^2 / Real.sqrt n) ∧
  (∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, (4 ≤ n ∧ Even n) →
    ‖x.cut n - x.band n‖ + ‖x.band n - x.high n‖ + ‖x.high n - x.full n‖ ≤
      ε * (Real.log n)^(-x.A)) ∧
  ∀ n, (4 ≤ n ∧ Even n) → |x.top n - x.primeTop n| ≤ ‖x.cut n - ∑ i, x.atom n i‖
