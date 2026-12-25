import TwistCompatibility.Elliptic.Mixed.Gaussian
import TwistCompatibility.Elliptic.Mixed.Proportion

noncomputable section
namespace TwistCompatibility.Elliptic.Mixed.Gaussian

open Module QuadraticAlgebra

/-- The exponents of i and 1+i, in that order. -/
abbrev V := F × F
def rep (a : V) : K := (if a.1 = 0 then 1 else i) * (if a.2 = 0 then 1 else 1+i)

/-- The affine Kummer equation, plus the class of the point at infinity. -/
def realized (a : V) : Prop :=
  a = 0 ∨ ∃ (x y : ℚ_[2]) (u : K), y^2 = x^3 + 4*x ∧ κ x = rep a * u^2

def B : Submodule F V := LinearMap.ker (LinearMap.fst F F F)

theorem classify (a : V) : realized a ↔ a ∈ B := by
  change realized a ↔ a.1 = 0
  constructor
  · rintro (rfl|⟨x,y,u,h,e⟩)
    · rfl
    by_contra ha
    by_cases hb : a.2 = 0
    · apply i_impossible x y h u
      simpa [rep,ha,hb] using e
    apply product_impossible x y h u
    simpa [rep,ha,hb] using e
  intro ha
  by_cases hb : a.2 = 0
  · exact Or.inl (Prod.ext ha hb)
  refine Or.inr ⟨2,4,1-i,by norm_num,?_⟩
  simp only [rep,ha,hb,ite_true,ite_false,one_mul,point_local]
  ring

/-- Norms of all represented rational classes have even dyadic valuation. -/
theorem rational_iff (a : V) :
    (∃ (r : ℚ) (z : K), rep a = (⟨r,0⟩ : K) * z^2) ↔ a.2 = 0 := by
  constructor
  · rintro ⟨r,z,h⟩
    by_contra h₂
    have hnorm : QuadraticAlgebra.norm (rep a) = 2 := by
      by_cases h₁ : a.1 = 0 <;> norm_num [rep,h₁,h₂,norm_def,i]
    rw [h, map_mul,map_pow,show QuadraticAlgebra.norm (⟨r,0⟩ : K) = (r:ℚ_[2])^2 by
      simp [norm_def,sq], ← mul_pow] at hnorm
    have hv := congrArg Padic.valuation hnorm
    rw [Padic.valuation_pow, Dyadic.vtwo] at hv
    norm_num at hv
    omega
  intro hb
  by_cases ha : a.1 = 0
  · exact ⟨1,1,by ext <;> norm_num [rep,ha,hb]⟩
  exact ⟨1/2,1+i,by ext <;> norm_num [rep,ha,hb,i,sq]⟩

def R : F →ₗ[F] V := LinearMap.inl F F F
def B₀ := rationalPart B R

theorem old_rational (a : V) :
    a ∈ LinearMap.range R ↔ ∃ (r : ℚ) (z : K), rep a = (⟨r,0⟩ : K) * z^2 := by
  rw [rational_iff]
  constructor
  · rintro ⟨u,rfl⟩
    rfl
  exact fun ha => ⟨a.1,Prod.ext rfl ha.symm⟩

theorem B₀_zero : B₀ = ⊥ := by
  rw [eq_bot_iff]
  intro a ha
  have hb : a.val.1 = 0 := a.property
  have ht : a.val ∈ LinearMap.range R := ha
  have hc := (rational_iff _).mp ((old_rational _).mp ht)
  change a = 0
  exact Subtype.ext (Prod.ext hb hc)

theorem dimensions : finrank F B = 1 ∧ h B₀ = 1 := by
  have hd : finrank F B = 1 := by
    have a := (LinearMap.fst F F F).finrank_range_add_finrank_ker
    have hs : Function.Surjective (LinearMap.fst F F F) := fun x => ⟨(x,0),rfl⟩
    rw [LinearMap.range_eq_top.mpr hs,finrank_prod,finrank_self,finrank_top,finrank_self] at a
    exact Nat.add_left_cancel a
  exact ⟨hd,by rw [Mixed.h,B₀_zero,finrank_bot,hd]⟩

theorem half : proportion (finrank F B) (h B₀) 0 0 true False = 1/2 := by
  rw [dimensions.1,dimensions.2]
  norm_num [proportion]

end TwistCompatibility.Elliptic.Mixed.Gaussian
