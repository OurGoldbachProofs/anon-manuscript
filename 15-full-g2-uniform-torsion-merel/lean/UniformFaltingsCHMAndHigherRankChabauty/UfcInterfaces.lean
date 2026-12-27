import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ufc

noncomputable section

abbrev base (K : Type) [Field K] := AlgebraicGeometry.Spec (CommRingCat.of K)

structure Curve where
  K : Type
  [fieldK : Field K]
  [numberK : NumberField K]
  X : AlgebraicGeometry.Scheme.{0}
  π : Quiver.Hom X (base K)
  smooth : AlgebraicGeometry.SmoothOfRelativeDimension 1 π
  proper : AlgebraicGeometry.IsProper π
  geom : AlgebraicGeometry.GeometricallyIntegral π

attribute [instance] Curve.fieldK Curve.numberK

abbrev Curve.Point (C : Curve) :=
  {P : Quiver.Hom (base C.K) C.X //
   CategoryTheory.CategoryStruct.comp P C.π = CategoryTheory.CategoryStruct.id _}

def Curve.degree (C : Curve) := Module.finrank ℚ C.K

def Curve.delta (C : Curve) := (NumberField.discr C.K).natAbs

def AtMost (C : Curve) (b : ℕ) : Prop := ∀ s : Finset C.Point, s.card ≤ b

def stratum (genus : Curve → ℕ) (g d : ℕ) :=
  {C : Curve | genus C = g ∧ C.degree = d}

structure Target where
  Y : AlgebraicGeometry.Scheme.{0}
  π : Quiver.Hom Y (base ℚ)
  proper : AlgebraicGeometry.IsProper π
  geom : AlgebraicGeometry.GeometricallyIntegral π

abbrev Target.Point (T : Target) (K : Type) [Field K] [NumberField K] :=
  {P : Quiver.Hom (base K) T.Y //
   CategoryTheory.CategoryStruct.comp P T.π =
     AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap ℚ K))}

def Target.Inside (T : Target) {K : Type} [Field K] [NumberField K]
    (Z : Set T.Y) (P : T.Point K) : Prop := ∀ x : base K, P.val x ∈ Z

def StrongBombieriLang (generalType : Target → Prop) : Prop :=
  ∀ T, generalType T → ∃ Z : Set T.Y, IsClosed Z ∧ Z ≠ Set.univ ∧
    ∀ (K : Type) [Field K] [NumberField K], {P : T.Point K | ¬ T.Inside Z P}.Finite

structure Projection (C : Curve) (e : ℕ) where
  coord : C.Point → C.K
  fibers : ∀ (s : Finset C.Point) (x : C.K), (∀ P ∈ s, coord P = x) → s.card ≤ e

structure Correspondence (T : Target) (m : ℕ) (S : Set Curve) where
  send : ∀ C ∈ S, (Fin m → C.Point) → Option (T.Point ℚ)

def PulledBack {S : Set Curve} {T : Target} {m : ℕ}
    (F : Correspondence T m S) (Z : Set T.Y) (E : Set (T.Point ℚ))
    (C : Curve) (hc : C ∈ S) (e D : ℕ) : Prop :=
  ∃ (f : Projection C e) (p : MvPolynomial (Fin m) C.K), p ≠ 0 ∧
    p.totalDegree ≤ D ∧ ∀ t : Fin m → C.Point,
    (∀ Q, F.send C hc t = some Q → T.Inside Z Q ∨ Q ∈ E) →
    MvPolynomial.eval (fun i => f.coord (t i)) p = 0

def PowerPlan (generalType : Target → Prop) : ℕ → Set Curve → Prop
  | 0, S => S = ∅
  | n+1, S => ∃ (T : Target) (m : ℕ) (F : Correspondence T m S),
    generalType T ∧ 0 < m ∧ ∀ Z : Set T.Y, IsClosed Z → Z ≠ Set.univ →
    ∀ E : Set (T.Point ℚ), E.Finite →
    ∃ (R : Set Curve) (e D : ℕ), R ⊆ S ∧ PowerPlan generalType n R ∧
      ∀ (C : Curve) (hc : C ∈ S), C ∉ R → PulledBack F Z E C hc e D

def Correlation (genus : Curve → ℕ) (generalType : Target → Prop) : Prop :=
  ∀ g d : ℕ, 2 ≤ g → 1 ≤ d → ∃ n, PowerPlan generalType n (stratum genus g d)

structure Invariants where
  genus : Curve → ℕ
  MW : Curve → Type
  [group : ∀ C, AddCommGroup (MW C)]
  [fg : ∀ C, Module.Finite ℤ (MW C)]
  conductor : Curve → ℕ
  orderL : Curve → ℕ

attribute [instance] Invariants.group Invariants.fg

def Invariants.rank (I : Invariants) (C : Curve) := Module.finrank ℤ (I.MW C)

def DimitrovGaoHabegger (I : Invariants) (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ C, 2 ≤ I.genus C → AtMost C (c (I.genus C) C.degree ^ (1 + I.rank C))

def StrongBSD (I : Invariants) : Prop :=
  ∀ C, I.rank C = I.orderL C

def ConductorRankBound (I : Invariants) (R : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ C, 2 ≤ I.genus C → I.rank C ≤ R (I.genus C) C.degree (I.conductor C) C.delta

def AnalyticOrderBound (I : Invariants) (A B : ℕ) : Prop :=
  ∀ C, 2 ≤ I.genus C → I.orderL C ≤
    A * (I.genus C * C.degree) + B * Nat.log 2 (I.conductor C * C.delta ^ (2 * I.genus C))

structure LineData (C : Curve) where
  height : C.K → ℝ
  radical : C.K → ℝ
  error : ℝ → ℝ

def EffectiveVojta (C : Curve) (L : LineData C) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ t : C.K, t ≠ 0 → t ≠ 1 →
    (1 - ε) * L.height t ≤ L.radical t + Real.log C.delta + L.error ε

structure BelyiData (C : Curve) where
  degree : ℕ
  pos : 0 < degree
  image : C.Point → Option C.K
  size : Fin 3 → ℕ
  index : (i : Fin 3) → Fin (size i) → ℕ
  indexPos : ∀ i j, 0 < index i j
  fibers : ∀ i, ∑ j, index i j = degree
  heightLoss : ℝ
  radicalLoss : ℝ
  exceptional : ℝ

def BelyiData.support {C : Curve} (B : BelyiData C) := ∑ i, B.size i

def BelyiData.ram {C : Curve} (B : BelyiData C) :=
  ∑ i, ∑ j, (B.index i j - 1)

def Belyi (C : Curve) (g : ℕ) (B : BelyiData C) : Prop :=
  B.ram + 2 = 2 * B.degree + 2 * g

def HeightComparison (C : Curve) (g : ℕ) (B : BelyiData C)
    (H : C.Point → ℝ) (L : LineData C) : Prop :=
  ∀ P, match B.image P with
    | none => H P ≤ B.exceptional
    | some t => ((t = 0 ∨ t = 1) → H P ≤ B.exceptional) ∧ (t ≠ 0 → t ≠ 1 →
      (B.degree : ℝ) * H P - B.heightLoss ≤ L.height t ∧
      L.radical t ≤ ((B.support : ℝ) + (g - 1 : ℝ) / 2) * H P + B.radicalLoss)

end

def EllipticChabauty {K : Type*} [Field K] [CharZero K]
    (g h : Polynomial K) (T : Set ℤ) (cap : ℤ → ℕ) : Prop :=
  ∀ d ∈ T, ∀ s : Finset ℚ,
    (∀ x ∈ s, ∃ u v : K, g.eval (x : K) = d*u^2 ∧ h.eval (x : K) = d*v^2) →
    s.card ≤ cap d

end Ufc
