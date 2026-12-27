import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan

structure Ground where
  carrier : Type
  field : Field carrier
  number : @NumberField carrier field

attribute [instance] Ground.field Ground.number

noncomputable def degree (K : Ground) : ℕ := Module.finrank ℚ K.carrier

def HasLevelRoot (K : Ground) : Prop := ∃ z : K.carrier, IsPrimitiveRoot z 29

structure SiegelModel where
  point : Type
  rational : Ground → Set point
  closed : Set point → Prop
  irreducible : Set point → Prop
  positive : Set point → Prop
  generalType : Set point → Prop

def GeometricallyMordellic (X : SiegelModel) : Prop :=
  ∀ Y : Set X.point, X.closed Y → X.irreducible Y → X.positive Y → X.generalType Y

def Brunebarbe (A : ℕ → ℕ → SiegelModel) : Prop :=
  ∀ g n : ℕ, 0 < g → 12 * g < n → GeometricallyMordellic (A g n)

def ThreefoldCriterion (A : ℕ → ℕ → SiegelModel) : Prop :=
  ∀ n : ℕ, 4 ≤ n → (A 2 n).generalType Set.univ

def OutsideLocus (X : SiegelModel) : Prop :=
  ∀ D : ℕ, ∃ Z : Set X.point, X.closed Z ∧ Z ≠ Set.univ ∧ ∃ b : ℕ,
    ∀ L : Ground, HasLevelRoot L → degree L ≤ D →
    ∀ T : Finset X.point, (∀ x ∈ T, x ∈ X.rational L ∧ x ∉ Z) → T.card ≤ b

/-- One field at a time. This does not bound the union over extensions. -/
def PointCap (X : SiegelModel) (D b : ℕ) : Prop :=
  ∀ L : Ground, HasLevelRoot L → degree L ≤ D →
    ∀ T : Finset X.point, (∀ x ∈ T, x ∈ X.rational L) → T.card ≤ b

def Family383AV (X : SiegelModel) : Prop :=
  GeometricallyMordellic X → ∀ e : ℕ, 0 < e → ∃ b : ℕ,
    ∀ L : Ground, HasLevelRoot L → degree L = 28 * e →
    ∀ T : Finset X.point, (∀ x ∈ T, x ∈ X.rational L) → T.card ≤ b

def CyclotomicTower : Prop :=
  ∀ L : Ground, HasLevelRoot L → ∃ e : ℕ, 0 < e ∧ degree L = 28 * e

instance primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

abbrev LocalGroup (p : Nat.Primes) := Matrix.GeneralLinearGroup (Fin 2) (PadicInt p.val)

abbrev IntegralGroup := (p : Nat.Primes) → LocalGroup p

abbrev ResidualGroup (p : Nat.Primes) := Matrix.GeneralLinearGroup (Fin 2) (ZMod p.val)

noncomputable def determinant : IntegralGroup →* ((p : Nat.Primes) → (PadicInt p.val)ˣ) where
  toFun g p := Matrix.GeneralLinearGroup.det (g p)
  map_one' := by funext p; exact map_one Matrix.GeneralLinearGroup.det
  map_mul' x y := by funext p; exact map_mul Matrix.GeneralLinearGroup.det (x p) (y p)

noncomputable def reduction (p : Nat.Primes) (e : ℕ) :
    IntegralGroup →* Matrix.GeneralLinearGroup (Fin 2) (ZMod (p.val ^ e)) :=
  (Matrix.GeneralLinearGroup.map (PadicInt.toZModPow e)).comp (Pi.evalMonoidHom LocalGroup p)

noncomputable def residual (p : Nat.Primes) : IntegralGroup →* ResidualGroup p :=
  (Matrix.GeneralLinearGroup.map PadicInt.toZMod).comp (Pi.evalMonoidHom LocalGroup p)

/-- Specialize the family to the Tate representations of geometrically
non-CM curves with a choice of bases. -/
structure CurveDatum where
  base : Ground
  curve : WeierstrassCurve base.carrier
  smooth : curve.IsElliptic
  representation : Field.absoluteGaloisGroup base.carrier →* IntegralGroup

noncomputable def imageOf (E : CurveDatum) : Subgroup IntegralGroup := E.representation.range

noncomputable def modImage (E : CurveDatum) (p : Nat.Primes) : Subgroup (ResidualGroup p) :=
  (imageOf E).map (residual p)

def FullSpecial {p : Nat.Primes} (H : Subgroup (ResidualGroup p)) : Prop :=
  Matrix.GeneralLinearGroup.det.ker ≤ H

def StableLine (p : Nat.Primes) (H : Subgroup (ResidualGroup p)) : Prop :=
  ∃ v : Fin 2 → ZMod p.val, v ≠ 0 ∧ ∀ h ∈ H, ∃ c : ZMod p.val,
    Matrix.mulVec h.val v = c • v

def QuadraticImage (p : Nat.Primes) (H : Subgroup (ResidualGroup p)) : Prop :=
  ∃ i : GaloisField p.val 2 →ₐ[ZMod p.val] Matrix (Fin 2) (Fin 2) (ZMod p.val),
    ∀ h ∈ H, ∃ a, i a = h.val

def DicksonInput : Prop :=
  ∀ (p : Nat.Primes) (H : Subgroup (ResidualGroup p)), 5 ≤ p.val → ¬FullSpecial H →
    ∃ J ≤ H, J.relIndex H ≤ 60 ∧ (StableLine p J ∨ QuadraticImage p J)

def CommonLevel (E : CurveDatum) (r : ℕ) (L : Ground) : Prop :=
  HasLevelRoot L ∧ degree L ≤ degree E.base * r * ((29 ^ 2 - 1) * (29 ^ 2 - 29))

def Heilbronn (h : ℕ → ℕ) : Prop :=
  ∀ b : ℕ, ∃ t : ℕ, ∀ p : Nat.Primes, t < p.val → b < h p.val

def LangeRealization (F : Set CurveDatum) (X : SiegelModel) (h : ℕ → ℕ) : Prop :=
  ∀ E ∈ F, ∀ (p : Nat.Primes) (J : Subgroup (ResidualGroup p)),
    29 < p.val → J ≤ modImage E p → StableLine p J →
    ∃ L : Ground, CommonLevel E (J.relIndex (modImage E p)) L ∧
    ∃ (f : Fin (h p.val) → X.point) (rev : Fin (h p.val) → Fin (h p.val)),
    (∀ a, f a ∈ X.rational L) ∧ ∀ a b, f a = f b → b = a ∨ b = rev a

noncomputable def unitNorm (p : Nat.Primes) : (GaloisField p.val 2)ˣ →* (ZMod p.val)ˣ :=
  Units.map (Algebra.norm (ZMod p.val))

abbrev Anti (p : Nat.Primes) := {a : (GaloisField p.val 2)ˣ // unitNorm p a = -1}

def IsScalar {p : Nat.Primes} (a : Anti p) : Prop :=
  ∃ c : ZMod p.val, algebraMap (ZMod p.val) (GaloisField p.val 2) c = a.val.val

abbrev Genuine (p : Nat.Primes) := {a : Anti p // ¬ IsScalar a}

noncomputable def parameter {p : Nat.Primes} (a : Genuine p) : GaloisField p.val 2 :=
  a.val.val.val

def SignedEquivalent {K : Type} [Field K] (a b : K) : Prop :=
  b = a ∨ b = -a ∨ b = a⁻¹ ∨ b = -(a⁻¹)

/-- The two restrictions of a polarized isomorphism permute the
minimal elliptic factors up to sign. Use only the induced kernel inclusion. -/
def FactorTransport {K : Type} [Field K] (a b : K) : Prop :=
  ∃ s t : K, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧
    ((∀ x : K, t * (a * x) = b * (s * x)) ∨ (∀ x : K, t * x = b * (s * (a * x))))

def KaniRealization (F : Set CurveDatum) (X : SiegelModel) : Prop :=
  ∀ E ∈ F, ∀ (p : Nat.Primes) (J : Subgroup (ResidualGroup p)),
    29 < p.val → J ≤ modImage E p → QuadraticImage p J →
    ∃ L : Ground, CommonLevel E (J.relIndex (modImage E p)) L ∧
    ∃ f : Genuine p → X.point, (∀ a, f a ∈ X.rational L) ∧
      ∀ a b, f a = f b → FactorTransport (parameter a) (parameter b)

/-- Congruence neighbourhoods separate a closed subgroup from each nonmember. -/
def CongruenceClosed (H : Subgroup IntegralGroup) : Prop :=
  ∀ g : IntegralGroup, (∀ (T : Finset Nat.Primes) (k : Nat.Primes → ℕ), (∀ p, 1 ≤ k p) →
    ∃ h ∈ H, ∀ p ∈ T, reduction p (k p) h = reduction p (k p) g) → g ∈ H

def CompactImage (F : Set CurveDatum) : Prop :=
  ∀ E ∈ F, CongruenceClosed (imageOf E)

def FiniteLevelInput (F : Set CurveDatum) : Prop :=
  ∀ d : ℕ, 0 < d → ∀ S : Finset Nat.Primes, ∃ e : Nat.Primes → ℕ,
    (∀ p ∈ S, 0 < e p) ∧ ∀ E ∈ F, degree E.base ≤ d →
    ∀ g : IntegralGroup, (∀ p ∈ S, reduction p (e p) g = 1) →
      ∃ h ∈ imageOf E, ∀ p ∈ S, h p = g p

def LocalCommutators : Prop :=
  ∀ (S : Finset Nat.Primes) (e : Nat.Primes → ℕ), (∀ p ∈ S, 0 < e p) →
  ∀ H : Subgroup IntegralGroup,
    (∀ g : IntegralGroup, (∀ p ∈ S, reduction p (e p) g = 1) →
      ∃ h ∈ H, ∀ p ∈ S, h p = g p) →
    ∀ g : IntegralGroup, determinant g = 1 → (∀ p ∈ S, reduction p (2 * e p) g = 1) →
      ∃ h ∈ H, determinant h = 1 ∧ ∀ p ∈ S, h p = g p

def WeilDeterminant (F : Set CurveDatum) : Prop :=
  ∀ E ∈ F, 0 < ((imageOf E).map determinant).index ∧
    ((imageOf E).map determinant).index ≤ degree E.base

end SerreUniformitySiegelAndNonSplitCartan
