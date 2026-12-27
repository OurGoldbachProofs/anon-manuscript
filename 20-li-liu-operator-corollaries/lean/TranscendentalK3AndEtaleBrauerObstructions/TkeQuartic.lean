import TranscendentalK3AndEtaleBrauerObstructions.TkeDescent
import TranscendentalK3AndEtaleBrauerObstructions.TkeSurfaceLocal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TranscendentalK3AndEtaleBrauerObstructions
namespace Bielliptic

def g {R : Type*} [CommRing R] (x z : R) : R :=
  3*(x^4-54*x^2*z^2-117*x*z^3-243*z^4)

def curve {F : Type*} [Field F] (d : F) : Prop :=
  ∃ x z y, (x ≠ 0 ∨ z ≠ 0) ∧ d*y^2 = g x z

def left {F : Type*} [Field F] : Option F → F
  | none => 1
  | some x => x^2+1

def right {F : Type*} [Field F] : Option F → F
  | none => 1
  | some x => x^2+2

/-- The quotient chart where the first quadratic is nonzero, including both infinities. -/
def patch (F : Type*) [Field F] : Prop :=
  ∃ (u : Option F) (w x z r : F), left u ≠ 0 ∧ (x ≠ 0 ∨ z ≠ 0) ∧
    w^2 = left u * right u ∧ r^2 = left u * g x z

theorem sectionAtInfinity {F : Type*} [Field F] (h : curve (1:F)) : patch F := by
  obtain ⟨x,z,y,n,e⟩ := h
  exact ⟨none,1,x,z,y,one_ne_zero,n,by simp [left,right],by simpa [left] using e⟩

theorem allTwists (u : Option ℚ) (w : ℚ) (h : w^2 = left u * right u) :
    IsSquare (left u) ∧ IsSquare (right u) := by
  cases u with
  | none => simp [left,right]
  | some x => exact Descent.coverSquare x w h

theorem liftTwist {d y z : ℚ} {u : Option ℚ} (h : d*y^2 = left u)
    (k : d*z^2 = right u) : IsSquare d := by
  have hu : 0 < left u := by cases u <;> simp only [left] <;> positivity
  obtain ⟨a,e⟩ := (allTwists u (d*y*z) (by rw [← h,← k]; ring)).1
  have hy : y ≠ 0 := by rintro rfl; rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at h; exact hu.ne h
  refine ⟨a/y,?_⟩
  field_simp
  linear_combination h+e

theorem negative {u : Option ℝ} {y : ℝ} : (-1:ℝ)*y^2 ≠ left u := by
  have h : 0 < left u := by cases u <;> simp only [left] <;> positivity
  nlinarith

theorem reduction : patch ℚ ↔ curve (1:ℚ) := by
  refine ⟨?_,sectionAtInfinity⟩
  rintro ⟨u,w,x,z,r,hn,n,h,e⟩
  obtain ⟨a,ha⟩ := (allTwists u w h).1
  have na := left_ne_zero_of_mul (ha ▸ hn : a*a ≠ 0)
  refine ⟨x,z,r/a,n,?_⟩
  rw [one_mul,div_pow,e,ha,← sq]
  field_simp

theorem viaSquare {F : Type*} [Field F] [CharZero F] :
    IsSquare (-1:F) ∨ IsSquare (-33:F) ∨ IsSquare (33:F) → curve (1:F) := by
  rintro (⟨u,h⟩|⟨u,h⟩|⟨u,h⟩)
  · exact ⟨0,1,27*u,.inr one_ne_zero,by unfold g; linear_combination -729*h⟩
  · exact ⟨8,1,7*u,.inr one_ne_zero,by unfold g; linear_combination -49*h⟩
  · exact ⟨9,1,9*u,.inr one_ne_zero,by unfold g; linear_combination -81*h⟩

theorem atReal : curve (1:ℝ) :=
  viaSquare (.inr (.inr ⟨Real.sqrt 33,by rw [← sq,Real.sq_sqrt (by norm_num)]⟩))

theorem smallThree : ((-11:ℤ) : ZMod 3) ≠ 0 ∧ ((-11:ℤ) : ZMod 3) = 1*1 := by decide +kernel
theorem smallEleven : ((3:ℤ) : ZMod 11) ≠ 0 ∧ ((3:ℤ) : ZMod 11) = 5*5 := by decide +kernel

theorem atPrime (p : ℕ) [Fact p.Prime] : curve (1:ℚ_[p]) := by
  by_cases hp : p = 2
  · subst p
    obtain ⟨r,hr⟩ := Ternary.dyadic_one (x := -7) (by rw [map_neg,map_ofNat]; decide)
    have e := congrArg (algebraMap ℤ_[2] ℚ_[2]) hr
    rw [map_pow,map_neg,map_ofNat] at e
    exact ⟨-6,1,9*algebraMap ℤ_[2] ℚ_[2] r,.inr one_ne_zero,by rw [mul_pow,e]; norm_num [g]⟩
  have lift {a : ℤ} (n : (a:ZMod p) ≠ 0) (s : IsSquare (a:ZMod p)) :
      IsSquare (a:ℚ_[p]) := by
    obtain ⟨r,e⟩ := Surface.root_unit hp (a := a) (by rwa [map_intCast]) (by rwa [map_intCast])
    have k := congrArg (algebraMap ℤ_[p] ℚ_[p]) e
    rw [map_pow,map_intCast,sq] at k
    exact ⟨_,k.symm⟩
  by_cases p3 : p=3
  · subst p
    have ht : IsSquare ((-11:ℤ):ℚ_[3]) :=
      lift smallThree.1 ⟨1,smallThree.2⟩
    obtain ⟨r,hr⟩ := ht
    push_cast at hr
    exact ⟨-3,1,9*r,.inr one_ne_zero,by unfold g; linear_combination -81*hr⟩
  by_cases pe : p=11
  · subst p
    obtain ⟨r,hr⟩ := lift (a := 3) smallEleven.1 ⟨5,smallEleven.2⟩
    push_cast at hr
    exact ⟨1,0,r,.inl one_ne_zero,by unfold g; linear_combination -hr⟩
  have n : ((33:ℤ):ZMod p) ≠ 0 := by
    have h : ¬ p ∣ 33 := by
      rw [show 33 = 3*11 by decide,(Fact.out : p.Prime).dvd_mul,
        Nat.prime_dvd_prime_iff_eq Fact.out (by decide),Nat.prime_dvd_prime_iff_eq Fact.out (by decide)]
      tauto
    exact_mod_cast (show ((33:ℕ) : ZMod p) ≠ 0 by rwa [Ne,ZMod.natCast_eq_zero_iff])
  apply viaSquare
  by_cases m : IsSquare ((-1:ℤ):ZMod p)
  · left; simpa using lift (by simp) m
  by_cases t : IsSquare ((33:ℤ):ZMod p)
  · right; right; simpa using lift n t
  right; left
  have h := Surface.nonsquare_mul m t
  rw [← Int.cast_mul,show (-1:ℤ)*33 = -33 by decide] at h
  simpa using lift (by rw [Int.cast_neg]; exact neg_ne_zero.mpr n) h

theorem localPoints : patch ℝ ∧ ∀ p : ℕ, ∀ [Fact p.Prime], patch ℚ_[p] :=
  ⟨sectionAtInfinity atReal,fun p _ => sectionAtInfinity (atPrime p)⟩

end Bielliptic
end TranscendentalK3AndEtaleBrauerObstructions
