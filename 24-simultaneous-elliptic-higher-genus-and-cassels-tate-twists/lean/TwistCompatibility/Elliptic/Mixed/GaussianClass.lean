import TwistCompatibility.Elliptic.Mixed.RationalClasses
import TwistCompatibility.Elliptic.Mixed.Joint

noncomputable section
namespace TwistCompatibility.Elliptic.Mixed.Gaussian

attribute [local instance] noSquare

open Module

def atTwo (q : ℕ) (c : K) : Prop :=
  IsSquare c ∨ ∃ (x y : ℚ_[2]) (u : K), y^2 = x^3 + 4*(q:ℚ_[2])^2*x ∧
    (⟨x,-2*q⟩ : K) = c * u^2

theorem two_criterion (q : ℕ) (hq : q % 24 = 17)
    {n b : GaussianInt} {a : V} (hb : b ≠ 0) (ha : represents n b a) :
    atTwo q (completion n / completion b) ↔ a ∈ B := by
  obtain ⟨t,ht,h⟩ := local_rep hb ha
  rw [← old_twist q hq,and_iff_left (real_place _),atTwo,h,square_twist _ _ ht,twistedLocal]
  apply or_congr_right
  constructor
  · rintro ⟨x,y,u,hp,he⟩
    exact ⟨x,y,t*u,hp,by rw [he,mul_pow,mul_assoc]⟩
  rintro ⟨x,y,u,hp,he⟩
  exact ⟨x,y,u/t,hp,by rw [he,div_pow]; field_simp⟩

/-- The supported fractions satisfying the actual dyadic Kummer equation,
modulo Gaussian rational squares. -/
def oldClasses (q : ℕ) : Set V := {a | ∃ n b : GaussianInt,
  n ≠ 0 ∧ b ≠ 0 ∧ evenAway (n*b) ∧ represents n b a ∧
    atTwo q (completion n / completion b) ∧ archimedean a}

theorem old_exact (q : ℕ) (hq : q % 24 = 17) : oldClasses q = (B : Set V) := by
  ext a
  constructor
  · rintro ⟨_,b,_,hb,_,ha,ht,_⟩
    exact (two_criterion q hq hb ha).mp ht
  intro h
  have hr : represents (integral a) 1 a := ⟨1,1,one_ne_zero,one_ne_zero,by simp⟩
  exact ⟨integral a,1,(integral_supported a).1,one_ne_zero,by simpa using
    (integral_supported a).2,hr,(two_criterion q hq one_ne_zero hr).mpr h,real_place a⟩

theorem old_dimensions (q : ℕ) (hq : q % 24 = 17) :
    oldClasses q = (B : Set V) ∧ finrank F B = 1 ∧ h B₀ = 1 :=
  ⟨old_exact q hq,dimensions⟩

/-- On the old line, the only nonzero class is 1+i. -/
theorem generator (a : B) : a.val = 0 ∨ a.val = (0,1) := by
  have h₁ : a.val.1 = 0 := a.property
  rcases (by decide +kernel : ∀ z : F, z = 0 ∨ z = 1) a.val.2 with h₂|h₂
  · exact Or.inl (Prod.ext h₁ h₂)
  exact Or.inr (Prod.ext h₁ h₂)

theorem residue_on_line (q : ℕ) (j : ZMod q) (a : B) :
    character q j a = 0 ↔ quadratic q ((1+j)^a.val.2.val) := by
  rcases generator a with ha|ha
  · have hz : a = 0 := Subtype.ext ha
    have ht : quadratic q 1 := ⟨1,one_pow _⟩
    simp [hz,ht]
  have hs : (LinearMap.snd F F F).domRestrict B a = 1 := congrArg Prod.snd ha
  rw [ha,character]
  by_cases h : quadratic q (1+j) <;> simp [h,hs,ZMod.val_one]

/-- The exact outcomes when the new unit tests are the residue signs.
This pair of outcomes does not need any parity theorem. -/
theorem joint_decision {U P : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [AddCommGroup P] [Module F P] [FiniteDimensional F P]
    {X S : Submodule F U} (e : B ≃ₗ[F] X) (L : Localization X S P true)
    (q : ℕ) (j : ZMod q)
    (he : ∀ a : B, L.unit (e a) = 0 ↔ quadratic q ((1+j)^a.val.2.val)) :
    s S = 0 ↔ ¬ quadratic q (1+j) := by
  let φ := (character q j).comp e.symm.toLinearMap
  have hr : reads L φ := by
    intro x
    obtain ⟨a,rfl⟩ := e.surjective x
    rw [he,← residue_on_line]
    simp [φ]
  have hv : φ = 0 ↔ character q j = 0 := by
    constructor
    · intro h
      apply LinearMap.ext
      intro a
      simpa [φ] using DFunLike.congr_fun h (e a)
    intro h
    simp [φ,h]
  have hf : finrank F X = 1 := e.finrank_eq.symm.trans dimensions.1
  have hs : s S = 0 ↔ ell L ≠ 0 := by
    have hd := dimension L
    have ht := local_bound L
    rw [Bool.toNat_true] at ht
    omega
  rw [hs,ne_eq,reads_zero hr,hv,← success,pass,dimensions.1]
  simp

theorem two_outcomes {U P : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [AddCommGroup P] [Module F P] [FiniteDimensional F P]
    {X S T : Submodule F U} (e : B ≃ₗ[F] X)
    (L : Localization X S P true) (M : Localization X T P true)
    (hL : ∀ a : B, L.unit (e a) = 0 ↔ quadratic 17 ((1+4)^a.val.2.val))
    (hM : ∀ a : B, M.unit (e a) = 0 ↔ quadratic 41 ((1+9)^a.val.2.val)) :
    s S = 0 ∧ 1 ≤ s T ∧ (s T % 2 = 0 → s T = 2) := by
  have hs := (joint_decision e L 17 4 hL).mpr seventeen.2.2.2.1
  have ht : s T ≠ 0 := fun h => (joint_decision e M 41 9 hM).mp h forty_one.2.2.2.1
  have hx := e.finrank_eq.symm.trans dimensions.1
  have hd := dimension M
  have hb := local_bound M
  rw [Bool.toNat_true] at hb
  exact ⟨hs,by omega,by omega⟩

local instance sectionCharacters : Fintype (Dual F (⊤ : Submodule F B)) := by
  let : Finite (Dual F (⊤ : Submodule F B)) := Module.finite_of_finite F
  exact Fintype.ofFinite _

theorem exact_rates :
    fraction (fun ψ : Dual F (⊤ : Submodule F B) =>
      pass (finrank F B) 0 0 true
        (extend (show IsCompl B₀ ⊤ from by rw [B₀_zero]; exact isCompl_bot_top) 0 ψ ≠ 0)) = 1/2 := by
  rw [exact_proportion]
  simpa using half

end TwistCompatibility.Elliptic.Mixed.Gaussian
