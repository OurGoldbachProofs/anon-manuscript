import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Exact harvested statement definitions for all 4 standalone pure-Mathlib
community-proved tasks integrated into Manuscript 14 (`EllipticArtin`).

Each `Prop` definition matches the corresponding verbatim harvested theorem in
`lean/Harvested/Conjectures/Erdos/Ms14*.lean` (`import Mathlib` only, zero `open`).
-/

namespace EllipticArtin.Community

noncomputable section

/-- Task 01 (`L-erdos-ms14-gl2-bruhat-mackey-and-littlewood-cost`, §§2 & 3.3): GL_2(F_s) cardinalities, Bruhat–Mackey induced character orthonormality, parabolic-unipotent decomposition, and Borel Littlewood spectral cost. -/
def CommunityMs14Gl2BruhatMackeyAndLittlewoodCostStmt : Prop :=
  (letI := Classical.propDecidable;
  ∀ (s : ℕ) [Fact (Nat.Prime s)],
    let G := Matrix.GeneralLinearGroup (Fin 2) (ZMod s)
    let B : Finset G := Finset.univ.filter (fun g => g.val 1 0 = 0)
    let N₀ : Finset G := Finset.univ.filter (fun g => g.val 1 0 = 0 ∧ g.val 1 1 = 1)
    let xiExt : ((ZMod s)ˣ →* ℂ) → ZMod s → ℂ := fun ξ a =>
      if h : a = 0 then 0 else ξ (Units.mk0 a h)
    let ψ : ((ZMod s)ˣ →* ℂ) → G → ℂ := fun ξ g =>
      ((B.card : ℂ)⁻¹) *
        (Finset.univ.filter (fun x : G => x⁻¹ * g * x ∈ B)).sum
          (fun x => xiExt ξ ((x⁻¹ * g * x).val 1 1))
    let St : G → ℂ := fun g => ψ 1 g - 1
    Fintype.card G = s * (s - 1) * (s ^ 2 - 1) ∧
    B.card = s * (s - 1) ^ 2 ∧
    N₀.card = s * (s - 1) ∧
    (Finset.univ.filter (fun g : G => g ≠ 1 ∧ Matrix.det (g.val - 1) = 0)).card =
      s ^ 3 - 2 * s - 1 ∧
    St 1 = (s : ℂ) ∧
    (∀ ξ : (ZMod s)ˣ →* ℂ, ψ ξ 1 = ((s + 1 : ℕ) : ℂ)) ∧
    (∀ ξ ξ' : (ZMod s)ˣ →* ℂ,
      ((Fintype.card G : ℂ)⁻¹) *
        Finset.univ.sum (fun g : G => ψ ξ g * starRingEnd ℂ (ψ ξ' g)) =
      (if ξ = ξ' then (1 : ℂ) else 0) + (if ξ = 1 ∧ ξ' = 1 then (1 : ℂ) else 0)) ∧
    (∃ χs : Finset ((ZMod s)ˣ →* ℂ),
      χs.card = s - 1 ∧
      (∀ ξ : (ZMod s)ˣ →* ℂ, ξ ∈ χs) ∧
      (∀ g : G,
        (((Finset.univ.filter (fun x : G => x⁻¹ * g * x ∈ N₀)).card : ℂ) / (N₀.card : ℂ)) =
          1 + St g + (χs.erase 1).sum (fun ξ => ψ ξ g)) ∧
      (∀ f : G → ℝ,
        (∀ g : G, Matrix.det (g.val - 1) = 0 → 1 ≤ f g) →
        let μ : ℝ := ((Fintype.card G : ℝ)⁻¹) * Finset.univ.sum f
        (s : ℝ) * (1 - μ) ≤
          (s : ℝ) * ‖((Fintype.card G : ℂ)⁻¹) *
            Finset.univ.sum (fun g : G => (f g : ℂ) * starRingEnd ℂ (St g))‖ +
          (χs.erase 1).sum (fun ξ =>
            ((s + 1 : ℕ) : ℝ) * ‖((Fintype.card G : ℂ)⁻¹) *
              Finset.univ.sum (fun g : G => (f g : ℂ) * starRingEnd ℂ (ψ ξ g))‖))))

/-- Task 02 (`L-erdos-ms14-four-shift-tent-fourier-and-general-fejer-optimum`, §§5.4–5.5): General Fejér–Riesz spectral factorization, sharp first-coefficient bound cos(π/(J+2)), and discrete sine extremal attainment. -/
def CommunityMs14FourShiftTentFourierAndGeneralFejerOptimumStmt : Prop :=
  (
  ∀ (J : ℕ), 1 ≤ J →
    (∀ (a b : ℕ → ℝ),
      (∀ θ : ℝ,
        0 ≤ 1 + 2 * (Finset.Icc 1 J).sum (fun j =>
          a j * Real.cos ((j : ℝ) * θ) + b j * Real.sin ((j : ℝ) * θ))) →
      (∃ w : Fin (J + 1) → ℂ,
        (Finset.univ.sum (fun k : Fin (J + 1) => ‖w k‖ ^ 2) = 1) ∧
        (∀ θ : ℝ,
          1 + 2 * (Finset.Icc 1 J).sum (fun j =>
            a j * Real.cos ((j : ℝ) * θ) + b j * Real.sin ((j : ℝ) * θ)) =
            ‖Finset.univ.sum (fun k : Fin (J + 1) =>
              w k * Complex.exp (Complex.I * (k.val : ℂ) * (θ : ℂ)))‖ ^ 2)) ∧
      Real.sqrt (a 1 ^ 2 + b 1 ^ 2) ≤ Real.cos (Real.pi / ((J + 2 : ℕ) : ℝ))) ∧
    (let v : ℕ → ℝ := fun i => Real.sin (((i + 1 : ℕ) : ℝ) * Real.pi / ((J + 2 : ℕ) : ℝ))
     let S : ℝ := (Finset.range (J + 1)).sum (fun i => (v i) ^ 2)
     let cstar : ℕ → ℝ := fun j =>
       S⁻¹ * (Finset.range (J + 1 - j)).sum (fun i => v i * v (i + j))
     S = ((J + 2 : ℕ) : ℝ) / 2 ∧
     cstar 1 = Real.cos (Real.pi / ((J + 2 : ℕ) : ℝ)) ∧
     ∀ θ : ℝ,
       1 + 2 * (Finset.Icc 1 J).sum (fun j => cstar j * Real.cos ((j : ℝ) * θ)) =
         S⁻¹ * ‖(Finset.range (J + 1)).sum (fun k =>
           (v k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)))‖ ^ 2 ∧
       0 ≤ 1 + 2 * (Finset.Icc 1 J).sum (fun j => cstar j * Real.cos ((j : ℝ) * θ))))

/-- Task 03 (`L-erdos-ms14-mellin-energy-tail-and-gauss-laguerre-error`, §§6.1–6.2): Exact u^3 e^{-xu} tail integral, Laplace dual identity, all-order Gauss–Laguerre quadrature error, and rational Padé brackets. -/
def CommunityMs14MellinEnergyTailAndGaussLaguerreErrorStmt : Prop :=
  (let recPair : ℕ → ℝ → ℝ × ℝ → ℕ → ℝ × ℝ := fun a x init n =>
        Nat.rec init (fun k acc =>
          let m : ℝ := ((k + 2 : ℕ) : ℝ)
          (acc.2, (x + 2 * m + (a : ℝ) - 1) * acc.2 - (m - 1) * (m + (a : ℝ) - 1) * acc.1)) n
      let N_gl : ℕ → ℕ → ℝ → ℝ := fun a j x => (recPair a x (0, 1) (j - 1)).2
      let D_gl : ℕ → ℕ → ℝ → ℝ := fun a j x => (recPair a x (1, x + (a : ℝ) + 1) (j - 1)).2
      let p_lag : ℕ → ℕ → ℝ → ℝ := fun a j t =>
        (Finset.range (j + 1)).sum fun k =>
          (-1 : ℝ) ^ (j + k) *
            ((Nat.factorial j : ℝ) / (Nat.factorial k : ℝ)) *
            (Nat.choose (j + a) (j - k) : ℝ) * t ^ k
      let D_fn : ℝ → ℝ := fun x =>
        MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
          (fun u : ℝ => Real.exp (-(x * u)) / (1 + u) ^ 2)
      (∀ x : ℝ, 0 < x →
        MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (1 : ℝ)))
          (fun u : ℝ => u ^ 3 * Real.exp (-(x * u))) =
          Real.exp (-x) * (x ^ 3 + 3 * x ^ 2 + 6 * x + 6) / x ^ 4 ∧
        D_fn x =
          MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
            (fun t : ℝ => t * Real.exp (-t) / (x + t)) ∧
        1 - x * D_fn x =
          2 * MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
            (fun t : ℝ => (t ^ 2 * Real.exp (-t) / 2) / (x + t))) ∧
      (∀ (a j : ℕ) (x : ℝ), 1 ≤ j → 0 < x →
        let mu_int : ℝ :=
          MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
            (fun t : ℝ => (t ^ a * Real.exp (-t) / (Nat.factorial a : ℝ)) / (x + t))
        let err_int : ℝ :=
          MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
            (fun t : ℝ => ((p_lag a j t) ^ 2 / (x + t)) * (t ^ a * Real.exp (-t) / (Nat.factorial a : ℝ)))
        D_gl a j x = (-1 : ℝ) ^ j * p_lag a j (-x) ∧
        0 < D_gl a j x ∧
        mu_int - N_gl a j x / D_gl a j x = ((p_lag a j (-x)) ^ 2)⁻¹ * err_int ∧
        0 < mu_int - N_gl a j x / D_gl a j x) ∧
      (∀ (j : ℕ) (x : ℝ), 1 ≤ j → 0 < x →
        N_gl 1 j x / D_gl 1 j x < D_fn x ∧
        D_fn x < (1 - 2 * (N_gl 2 j x / D_gl 2 j x)) / x))

/-- Task 04 (`L-erdos-ms14-hall-subgroup-mobius-formula-and-abs-sum`, App. B §B.3): Hall–Weisner subgroup-lattice Möbius formula for finite abelian p-groups and product upper bound. -/
def CommunityMs14HallSubgroupMobiusFormulaAndAbsSumStmt : Prop :=
  (
  letI := Classical.propDecidable;
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (G : Type) [CommGroup G] [Finite G],
    IsPGroup p G →
    letI := Fintype.ofFinite (Subgroup G);
    letI : LocallyFiniteOrder (Subgroup G) :=
      LocallyFiniteOrder.ofFiniteIcc (fun _ _ => Set.toFinite _);
    (∀ (B A : Subgroup G), B ≤ A →
      let Q := A ⧸ (B.subgroupOf A);
      let i : ℕ := padicValNat p (Nat.card Q);
      IncidenceAlgebra.mu ℤ B A =
        if ∀ x : Q, x ^ p = 1 then (-1 : ℤ) ^ i * (p : ℤ) ^ (i * (i - 1) / 2) else 0) ∧
    (let t : ℕ := padicValNat p (Nat.card {x : G // x ^ p = 1});
     Nat.card {x : G // x ^ p = 1} = p ^ t ∧
     (Finset.univ.sum fun B : Subgroup G => |IncidenceAlgebra.mu ℤ B ⊤|) =
       ((Finset.range t).prod fun j => (1 : ℤ) + (p : ℤ) ^ j) ∧
     ((Finset.range t).prod fun j => (1 : ℤ) + (p : ℤ) ^ j) <
       5 * (p : ℤ) ^ (t * (t - 1) / 2)))

abbrev Task01Stmt : Prop := CommunityMs14Gl2BruhatMackeyAndLittlewoodCostStmt
abbrev Task02Stmt : Prop := CommunityMs14FourShiftTentFourierAndGeneralFejerOptimumStmt
abbrev Task03Stmt : Prop := CommunityMs14MellinEnergyTailAndGaussLaguerreErrorStmt
abbrev Task04Stmt : Prop := CommunityMs14HallSubgroupMobiusFormulaAndAbsSumStmt

end
end EllipticArtin.Community
