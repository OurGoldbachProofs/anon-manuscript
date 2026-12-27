import Mathlib
import UniformLangHeight.FiberInequality
import UniformLangHeight.EllipticOrbit
import UniformLangHeight.FieldAndCurve
import UniformLangHeight.TorsionCounting

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace UniformLangHeight.ArithmeticInputs

/-- A fixed smooth proper presentation. The index type consists of
geometric points. Degree is relative to the specified base field. -/
structure Presentation (X : Type*) where
  support : Set X
  closed : Set X → Prop
  degree : X → ℕ
  logCanonical : X → ℝ
  bigHeight : X → ℝ
  rootDisc : X → ℝ
  truncated : X → ℝ

def TruncatedVojta {X : Type*} (P : Presentation X) : Prop :=
  ∀ D : ℕ, 0 < D → ∀ ε : ℚ, 0 < ε →
    ∃ (Z : Set X) (C : ℕ), P.closed Z ∧ Z ≠ Set.univ ∧ P.support ⊆ Z ∧ 0 < C ∧
      ∀ x, P.degree x ≤ D → x ∉ Z →
        P.logCanonical x ≤ P.rootDisc x + P.truncated x + (ε:ℝ)*P.bigHeight x + C

theorem emptySpecialization {X G : Type*} {m : ℕ} {P : Presentation X}
    (hv : TruncatedVojta P) {D : ℕ} (hd : 0 < D) {ε : ℚ} (he : 0 < ε)
    (hz : ∀ x, P.truncated x = 0) (R : Set G) (f : (Fin m → G) → X)
    (hdeg : ∀ t, (∀ i, t i ∈ R) → P.degree (f t) ≤ D) :
    ∃ (Z : Set X) (C : ℕ), P.closed Z ∧ Z ≠ Set.univ ∧
      FiberInequality.EmptyBoundary R (f ⁻¹' Z) (P.logCanonical ∘ f)
        (P.rootDisc ∘ f) (P.bigHeight ∘ f) ε C := by
  obtain ⟨Z,C,hc,hp,_,_,h⟩ := hv D hd ε he
  refine ⟨Z,C,hc,hp,?_⟩
  intro t ht hn
  simpa only [Function.comp_apply,hz,add_zero] using h (f t) (hdeg t ht) hn

/-- Indices run over pairs of fields and degree-four maps. -/
def UniformSmallPoints {I : Type*} (X : I → Type*) (degree : I → ℕ)
    (height : ∀ i, X i → ℝ) (frame : I → ℝ) : Prop :=
  ∀ D : ℕ, 0 < D → ∃ (a : ℚ) (B : ℕ), 0 < a ∧ 1 ≤ B ∧
    ∀ i, degree i ≤ D → EllipticOrbit.SmallCount (height i) a (frame i) B

theorem oneConstant {I : Type*} {X : I → Type*} {degree : I → ℕ}
    {height : ∀ i, X i → ℝ} {frame : I → ℝ}
    (hs : UniformSmallPoints X degree height frame) {D : ℕ} (hd : 0 < D) :
    ∃ c : ℝ, 0 < c ∧ ∀ i, degree i ≤ D → 1 ≤ frame i →
      ∀ (u : ℝ) (x : ℕ → X i) (e : EllipticOrbit.Entries), 0 ≤ u →
        EllipticOrbit.Multiples (height i) x u →
        EllipticOrbit.WeierstrassBounds e (frame i) u → c*EllipticOrbit.target e ≤ u := by
  obtain ⟨a,B,ha,_,h⟩ := hs D hd
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  refine ⟨(EllipticOrbit.cost B a)⁻¹,by unfold EllipticOrbit.cost; positivity,?_⟩
  intro i hi hf u x e hu hx he
  rw [inv_mul_eq_div]
  exact EllipticOrbit.ellipticGap (h i hi) hx hu hf ha' he

/-- Each index is a field carrying the specified symplectic level.
The upper bound is on each point set separately. -/
def ModuliCount {I : Type*} (degree : I → ℕ) (points : I → Type*)
    (D B : ℕ) : Prop :=
  ∀ i, degree i ≤ D → ∀ T : Finset (points i), T.card ≤ B

theorem sliceCount {I : Type*} {degree : I → ℕ} {points : I → Type*}
    {D B m r : ℕ} (hu : ModuliCount degree points D B) {i : I} (hi : degree i ≤ D)
    (T : Finset (points i)) (hs : TorsionCounting.SliceEstimate r m T.card) :
    r ≤ m*B := hs.trans (Nat.mul_le_mul_left _ (hu i hi T))

/-- A single fixed smooth test function. The weighted function already
divides the prime-ideal sum by the density of the conjugacy class. -/
def ShortInterval {I : Type*} (degree disc : I → ℕ)
    (weighted : I → ℝ → ℝ → ℝ) (integral : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ x η : ℝ, 2 ≤ x → 0 < η → η ≤ 1 →
    FieldAndCurve.SmoothedClassBound (fun i => weighted i x η)
      (fun _ => η*x*integral)
      (fun i => c*Real.sqrt x*(Real.log (2*disc i : ℝ)+degree i*Real.log (1/η)))

theorem classTest {I : Type*} {degree disc : I → ℕ}
    {weighted : I → ℝ → ℝ → ℝ} {integral : ℝ}
    (hc : ShortInterval degree disc weighted integral) :
    ∃ c : ℝ, 0 < c ∧ ∀ i x, 2 ≤ x →
      c*Real.sqrt x*Real.log (2*disc i : ℝ) < x*integral → 0 < weighted i x 1 := by
  obtain ⟨c,hc',h⟩ := hc
  refine ⟨c,hc',?_⟩
  intro i x hx he
  apply FieldAndCurve.positiveWeight (h x 1 hx zero_lt_one le_rfl) (L := i)
  simpa using he

end UniformLangHeight.ArithmeticInputs

#print axioms UniformLangHeight.ArithmeticInputs.emptySpecialization
#print axioms UniformLangHeight.ArithmeticInputs.oneConstant
#print axioms UniformLangHeight.ArithmeticInputs.sliceCount
#print axioms UniformLangHeight.ArithmeticInputs.classTest
