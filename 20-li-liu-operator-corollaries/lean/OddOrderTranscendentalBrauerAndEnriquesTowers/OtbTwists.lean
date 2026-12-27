import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbPrimitive

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Enriques
open Descent
variable {K : Type*} [Field K]

def Equations (d x y z s t u : K) :=
  d*s^2=x*y+5*z^2 ∧ 5*d*t^2=5*z^2-x^2-2*x*y-2*y^2 ∧
  d*u^2=12*x^2+111*y^2+13*z^2

def Twist (d : K) := ∃ x y z s t u : K, ¬(x=0 ∧ y=0 ∧ z=0) ∧ Equations d x y z s t u

def Point (K : Type*) [Field K] := ∃ d : K, d ≠ 0 ∧ Twist d

theorem positive {d : ℝ} (h : Twist d) : 0 < d := by
  obtain ⟨x,y,z,s,t,u,n,_,_,e⟩ := h
  by_contra! hd
  have a := mul_nonpos_of_nonpos_of_nonneg hd (sq_nonneg u)
  exact n ⟨by nlinarith [sq_nonneg y,sq_nonneg z],by nlinarith [sq_nonneg x,sq_nonneg z],
    by nlinarith [sq_nonneg x,sq_nonneg y]⟩

def scaled (d : ℤ) (x y z : ℤ) :=
  IsSquare (d*(x*y+5*z^2)) ∧ IsSquare (d*(5*(5*z^2-x^2-2*x*y-2*y^2))) ∧
  IsSquare (d*(12*x^2+111*y^2+13*z^2))

theorem scaleDown (d k : ℤ) (hk : k ≠ 0) (x y z : ℤ)
    (h : scaled d (k*x) (k*y) (k*z)) : scaled d x y z := by
  obtain ⟨a,b,c⟩ := h
  refine ⟨square_scale hk ?_,square_scale hk ?_,square_scale hk ?_⟩
  · convert a using 1; ring
  · convert b using 1; ring
  · convert c using 1; ring

theorem divideSquare {d a : ℤ} (hd : Squarefree d) (h : IsSquare (d*a)) :
    ∃ s : ℤ, d*s^2=a := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨s,rfl⟩ := (hd.dvd_pow_iff_dvd two_ne_zero).mp
    (show d ∣ b^2 from ⟨a,by rw [sq,hb]⟩)
  refine ⟨s,mul_left_cancel₀ hd.ne_zero ?_⟩
  linear_combination -hb

structure Model (d x y z : ℤ) : Prop where
  prim : Primitive x y z
  pos : 0 < d
  free : Squarefree d
  first : ∃ s : ℤ, d*s^2=x*y+5*z^2
  second : ∃ t : ℤ, d*t^2=5*(5*z^2-x^2-2*x*y-2*y^2)
  third : ∃ u : ℤ, d*u^2=12*x^2+111*y^2+13*z^2

theorem integral (h : Point ℚ) : ∃ d x y z, Model d x y z := by
  obtain ⟨a,_,x,y,z,s,t,u,n,e,f,g⟩ := h
  obtain ⟨r,d,hd,hs⟩ := IsFractionRing.exists_sq_mul_squarefree ℤ a
  rw [algebraMap_int_eq] at hd
  subst a
  obtain ⟨k,X,Y,Z,hk,hx,hy,hz⟩ := clearThree x y z
  have m : scaled d X Y Z := by
    refine ⟨Rat.isSquare_intCast_iff.mp ⟨d*k*r*s,?_⟩,
      Rat.isSquare_intCast_iff.mp ⟨5*d*k*r*t,?_⟩,Rat.isSquare_intCast_iff.mp ⟨d*k*r*u,?_⟩⟩
    all_goals push_cast; rw [← hx,← hy,← hz]
    · linear_combination -d*k^2*e
    · linear_combination -5*d*k^2*f
    · linear_combination -d*k^2*g
  obtain ⟨l,v,w,⟨a,b,c⟩,p⟩ := normalize (scaled d) (scaleDown d)
    ⟨X,Y,Z,m,by rintro ⟨rfl,rfl,rfl⟩; simp [hk] at hx hy hz; exact n ⟨hx,hy,hz⟩⟩
  obtain ⟨U,hU⟩ := divideSquare hs c
  refine ⟨d,l,v,w,p,?_,hs,divideSquare hs a,divideSquare hs b,U,hU⟩
  by_contra! hn
  have hle := mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg U)
  apply p 2 Nat.prime_two
  have L : l=0 := by nlinarith [sq_nonneg v,sq_nonneg w]
  have V : v=0 := by nlinarith [sq_nonneg l,sq_nonneg w]
  have W : w=0 := by nlinarith [sq_nonneg l,sq_nonneg v]
  simp [L,V,W]
end Enriques
end OddOrderTranscendentalBrauerAndEnriquesTowers
end
