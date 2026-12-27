import K3HassePrincipleAndAllOrderFibrations.KhfFamilyValueMultiplicity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace K3HassePrincipleAndAllOrderFibrations

namespace Cubic
open Eisen
variable {K : Type*} [CommRing K]

def planeA (x y z : K) := (x-3*y)*(2*x-z)+8*z^2
def planeU (x y z : K) :=
  x*(x-3*y)^2-16*x*z*(x-3*y)+8*z^2*(x-3*y)-32*z^3
def planeV (x y z : K) :=
  (x-3*y)*(x^2-8*x*z-9*y^2+4*z^2)
def planeH (r x y z : K) := planeU x y z + r*planeV x y z

set_option maxHeartbeats 800000 in
lemma plane_identity (r x y z t : K) (hr : r^2+r+1=0)
    (hc : 5*x^3+9*y^3+10*z^3+12*t^3=0) :
    planeH r x y z * planeH (-(1+r)) x y z =
    2*(planeA x y z ^3 + 18*((x-3*y)*t)^3) := by
  unfold planeH
  have h :
      planeU x y z ^ 2 - planeU x y z * planeV x y z + planeV x y z ^ 2 =
      2*(planeA x y z ^3 + 18*((x-3*y)*t)^3) := by
    unfold planeU planeV planeA
    linear_combination -3*(x-3*y)^3*hc
  linear_combination h - planeV x y z^2*hr

lemma vanish_aux (x y z : K)
    (ha : planeA x y z = 0) (hu : planeU x y z = 0) (hv : planeV x y z = 0) :
    3*(x-3*y)*z*(5*x+y)=0 ∧ 6*y*(x-3*y)^2=0 := by
  unfold planeU planeV planeA at *
  constructor
  · linear_combination (x-3*y-8*z)*ha - 2*hu
  · linear_combination 2*hv-2*hu-8*z*ha

section
variable {k : Type*} [Field k] [NeZero (2:k)] [NeZero (3:k)] [NeZero (5:k)]
variable {r x y z t : k}

lemma chart_regular (hr : r^2+r+1=0) (hc : 5*x^3+9*y^3+10*z^3+12*t^3=0)
    (np : ¬(x=0 ∧ y=0 ∧ z=0 ∧ t=0)) (nc : ¬ ∃ c : k, c^3=18)
    (h : planeH r x y z=0) : planeH (-(1+r)) x y z ≠ 0 := by
  intro he
  have h2 := (NeZero.ne (2:k))
  have h3 := (NeZero.ne (3:k))
  have h5 := (NeZero.ne (5:k))
  have h6 : (6:k) ≠ 0 := by rw [show (6:k)=2*3 by ring]; exact mul_ne_zero h2 h3
  have h8 : (8:k) ≠ 0 := by rw [show (8:k)=2^3 by ring]; exact pow_ne_zero _ h2
  have e := plane_identity r x y z t hr hc
  rw [h,zero_mul,eq_comm] at e
  obtain ⟨ha,hb⟩ := cubic_zero nc ((mul_eq_zero.mp e).resolve_left h2)
  have hs : 1+2*r ≠ 0 := by
    intro hg
    apply h3
    linear_combination 4*hr - (1+2*r)*hg
  unfold planeH at h he
  have hv : planeV x y z = 0 := by
    exact (mul_eq_zero.mp (show (1+2*r)*planeV x y z=0 by linear_combination h-he)).resolve_left hs
  have hu : planeU x y z = 0 := by simpa [hv] using h
  by_cases hB : x-3*y=0
  · have hz : z = 0 := by simpa [planeA,hB,h8] using ha
    have ht : t^3+12*y^3=0 := by
      rw [sub_eq_zero.mp hB,hz] at hc
      apply mul_left_cancel₀ (show (12:k) ≠ 0 by
        rw [show (12:k)=2*6 by ring]; exact mul_ne_zero h2 h6)
      linear_combination hc
    by_cases ht0 : t = 0
    · have hy : y = 0 := by simpa [ht0,show (12:k)=2*6 by ring,h2,h6] using ht
      exact np ⟨by rw [sub_eq_zero.mp hB,hy,mul_zero],hy,hz,ht0⟩
    apply nc
    refine ⟨-6*y/t,?_⟩
    rw [div_pow,div_eq_iff (pow_ne_zero 3 ht0)]
    linear_combination -18*ht
  obtain ⟨hl,hy'⟩ := vanish_aux x y z ha hu hv
  have hy : y=0 := by simpa [h6,hB] using hy'
  have hx : x ≠ 0 := by simpa [hy] using hB
  have hz : z=0 := by simpa [h3,hB,hy,h5,hx] using hl
  simp [planeA,hy,hz,h2,hx] at ha

end
end Cubic

end K3HassePrincipleAndAllOrderFibrations
