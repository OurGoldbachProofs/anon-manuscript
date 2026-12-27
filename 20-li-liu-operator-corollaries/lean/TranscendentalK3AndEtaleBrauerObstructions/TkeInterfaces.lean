import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TranscendentalK3AndEtaleBrauerObstructions

namespace Window
noncomputable section

/-- A residue class in the Galois group of the eighth cyclotomic field. -/
def primes (a t : ℕ) : Finset ℕ :=
  (Finset.range (t+1)).filter (fun p => p.Prime ∧ p % 8 = a)

def theta (a t : ℕ) : ℝ := ∑ p ∈ primes a t, Real.log (p : ℝ)

/-- A generous explicit Chebotarev error after removal of higher prime powers. -/
def error (X : ℕ) : ℝ := 400 * Real.sqrt X * Real.log (16 * (X : ℝ)) ^ 2

/-- Two endpoint bounds, used only for residues 3 and 5 modulo eight. -/
def Endpoints (a X H : ℕ) : Prop :=
  ∀ t : ℕ, t = X ∨ t = X+H → |4 * theta a t - (t : ℝ)| ≤ error X

/-- The length must pay for two endpoint errors and the requested number of primes. -/
def Room (k X H : ℕ) : Prop :=
  2 ≤ X ∧ H ≤ X ∧ 2 * error X + 4 * k * Real.log ((X : ℝ)+H) ≤ H

end
end Window

namespace Bielliptic.Four

/-- Finite-field smooth points in a plane projection of the four-cover.
The two integer polynomials are the value and the directional derivative. -/
def GoodSections (value : ℤ → ℤ → ℤ → ℤ) (tangent : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → 11 < p → p ≠ 37 →
    ∃ b c d u v w : ℤ, (p:ℤ) ∣ value b c d ∧ ¬ (p:ℤ) ∣ tangent b c d u v w

end Bielliptic.Four

namespace Comparison

/-- Local invariants indexed by the real place 0 and the rational primes. -/
abbrev Profile := ℕ →₀ AddCircle (1:ℚ)

noncomputable def total (f : Profile) := f.sum (fun _ v => v)

/-- Coordinates for localization of constant classes in the ABHN sequence.
The finite components determine the component at infinity. -/
noncomputable def globalTrace (f : Profile) := f - Finsupp.single 0 (total f)

/-- A class, its local signs, and comparison with the determinant presentation.
Here rational and local arguments are coordinate representatives. -/
structure Plane [Fact (Nat.Prime 5)] (Q V X B : Type) [TopologicalSpace X] [AddCommGroup B]
    (rational : Q → ℚ → ℚ → Prop) (localChart : V → ℚ_[5] → ℚ_[5] → Prop)
    (value : ℚ_[5] → ℚ_[5] → ℚ) (symbol : ℕ → ℚˣ → ℚˣ → ℤ) where
  alpha : B
  algebraic : AddSubgroup B
  rho : ℕ
  diagonal : Q → X
  replaceAtFive : Q → V → X
  sign : B → X → ℕ → ℤ
  support : Finset ℕ
  period : -alpha = alpha
  rankOne : rho = 1 → ∀ b ∈ algebraic, ∀ x y, sign b x 5 = sign b y 5
  away : ∀ q v i, i ≠ 5 → sign alpha (replaceAtFive q v) i = sign alpha (diagonal q) i
  localClass : ∀ q v a b, localChart v a b →
    sign alpha (replaceAtFive q v) 5 = if value a b = 0 then 1 else -1
  globalClass : ∀ q (a b : ℚˣ), rational q a b → ∀ i, sign alpha (diagonal q) i = symbol i a b
  finite : ∀ x i, i ∉ support → sign alpha x i = 1
  continuous : ∀ i, Continuous (fun x => sign alpha x i)

/-- The two comparison maps used for the bielliptic quotient. The group T
is the finite Tate–Shafarevich group. Y is the adelic space of the four-cover.
The chosen point of the elliptic factor is held fixed. -/
structure BiellipticData (X B Y T : Type) [AddCommGroup T] (locally : ℤ → Prop)
    (hasPoint : Prop) where
  eval : B → X → Profile
  project : Y → X
  restriction : B → Profile
  pull : ∀ b y, eval b (project y) = globalTrace (restriction b)
  torsor : T
  neutral : torsor = 0 ↔ hasPoint
  pairing : T → T → AddCircle (1:ℚ)
  dual : ∀ t, (∀ s, pairing t s = 0) → t = 0
  cover : ℤ → Type
  classes : ℤ → Type
  projection : ∀ d, cover d → X
  evaluate : ∀ d, classes d → cover d → Profile
  forget : ∀ d, cover d → locally d
  pullback : T → classes 1
  cassels : ∀ s z, total (evaluate 1 (pullback s) z) = pairing torsor s

/-- Torsors descending to the base and restriction of classes after twisting.
F is the adelic fibre over a fixed rational point, X the total adelic space. -/
structure Lefschetz (F X : Type) where
  inclusion : F → X
  Test : Type
  Twist : Test → Type
  BaseLift : ∀ t, Twist t → Type
  Lift : ∀ t, Twist t → Type
  Class : ∀ t, Twist t → Type
  BaseClass : ∀ t, Twist t → Type
  map : ∀ t d, Lift t d → X
  eval : ∀ t d, Class t d → Lift t d → Profile
  baseValue : ∀ t d, BaseClass t d → BaseLift t d → Profile
  twistAtPoint : ∀ t, Σ d, BaseLift t d
  fibreProduct : ∀ t d, BaseLift t d → F → Lift t d
  cartesian : ∀ t d b z, map t d (fibreProduct t d b z) = inclusion z
  restrictClass : ∀ t d, Class t d → BaseClass t d
  compare : ∀ t d b z c, eval t d c (fibreProduct t d b z) =
    globalTrace (baseValue t d (restrictClass t d c) b)

end Comparison
end TranscendentalK3AndEtaleBrauerObstructions
