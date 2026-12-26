import TwistCompatibility.Genus2.MumfordV6.Classes

noncomputable section
namespace TwistCompatibility.Genus2.MumfordV6

open Polynomial PadicGeneral.Mumford
open scoped Classical

variable {K : Type*} [Field K] {u v w z f a b c t l : K[X]}

/-- A reduced Mumford pair on the affine odd-degree chart. -/
structure Pair (f : K[X]) where
  u : K[X]
  v : K[X]
  monic : u.Monic
  small : u.natDegree ≤ 2
  reduced : v.degree < u.degree
  on_curve : u ∣ v^2 - f

/-- Monic common divisor and a Bézout identity for the three input polynomials. -/
theorem bezout (hu : u.Monic) (w z : K[X]) :
    ∃ t a b c i j k : K[X], t.Monic ∧ u = t*a ∧ w = t*b ∧ z = t*c ∧
      i*a + j*b + k*c = 1 := by
  let g := EuclideanDomain.gcd u w
  let d := EuclideanDomain.gcd g z
  have hn : d ≠ 0 := fun e =>
    hu.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp
      (EuclideanDomain.gcd_eq_zero_iff.mp e).1).1
  obtain ⟨t,q,ht,hq,he⟩ := monic_factor hn
  have hd : t ∣ d := by rw [he]; exact dvd_mul_left _ _
  have hg : t ∣ g := hd.trans (EuclideanDomain.gcd_dvd_left _ _)
  obtain ⟨a,ha⟩ := hg.trans (EuclideanDomain.gcd_dvd_left _ _)
  obtain ⟨b,hb⟩ := hg.trans (EuclideanDomain.gcd_dvd_right _ _)
  obtain ⟨c,hc⟩ := hd.trans (EuclideanDomain.gcd_dvd_right _ _)
  let i := EuclideanDomain.gcdA u w
  let j := EuclideanDomain.gcdB u w
  let h := EuclideanDomain.gcdA g z
  let k := EuclideanDomain.gcdB g z
  have hx : g = u*i+w*j := EuclideanDomain.gcd_eq_gcd_ab _ _
  have hy : C q*t = g*h+z*k := he.symm.trans (EuclideanDomain.gcd_eq_gcd_ab _ _)
  rw [hx,ha,hb,hc] at hy
  refine ⟨t,a,b,c,C q⁻¹*i*h,C q⁻¹*j*h,C q⁻¹*k,ht,ha,hb,hc,?_⟩
  apply mul_left_cancel₀ ht.ne_zero
  calc
    _ = C q⁻¹ * (((t*a)*i+(t*b)*j)*h+(t*c)*k) := by ring
    _ = _ := by rw [← hy,← mul_assoc,← map_mul,inv_mul_cancel₀ hq,map_one,one_mul,mul_one]

/-- Cantor interpolation must retain repeated points of the same sign.
Only the gcd with the sum of the two ordinates cancels. -/
def Compose (f u v w z U V : K[X]) : Prop :=
  ∃ t a b c i j k : K[X], t.Monic ∧ u = t*a ∧ w = t*b ∧ v+z = t*c ∧
    i*a + j*b + k*c = 1 ∧ U = a*b ∧ t*V = i*u*z + j*w*v + k*(v*z+f)

theorem compose_exists (hu : u.Monic) (hv : u ∣ v^2-f) (w z : K[X]) :
    ∃ U V, Compose f u v w z U V := by
  obtain ⟨t,a,b,c,i,j,k,ht,ha,hb,hc,h1⟩ := bezout hu w (v+z)
  obtain ⟨p,hp⟩ := hv
  have he : v*z+f = t*(c*v-a*p) := by
    rw [mul_sub,← mul_assoc,← hc,← mul_assoc,← ha,← hp]
    ring
  refine ⟨a*b,i*a*z+j*b*v+k*(c*v-a*p),t,a,b,c,i,j,k,ht,ha,hb,hc,h1,rfl,?_⟩
  rw [he,ha,hb]
  ring

/-- The interpolation identities also hold for shared nonlinear factors. -/
theorem interpolate_product {i j k : K[X]} (ht : t.Monic)
    (hv : t*a ∣ v^2-f) (hz : t*b ∣ z^2-f) (hc : v+z = t*c)
    (h1 : i*a + j*b + k*c = 1)
    (hl : t*l = i*(t*a)*z + j*(t*b)*v + k*(v*z+f)) :
    a ∣ l-v ∧ b ∣ l-z ∧ t*(a*b) ∣ (v+z)*l-(v*z+f) ∧ a*b ∣ l^2-f := by
  obtain ⟨p,hp⟩ := hv
  obtain ⟨q,hq⟩ := hz
  let y := c*v-a*p
  have he : v*z+f = t*y := by
    unfold y
    rw [mul_sub,← mul_assoc,← hc,← mul_assoc,← hp]
    ring
  have he' : y = c*z-b*q := by
    apply mul_left_cancel₀ ht.ne_zero
    rw [← he,mul_sub,← mul_assoc,← hc,← mul_assoc,← hq]
    ring
  have hx : l = i*a*z+j*b*v+k*y := by
    apply mul_left_cancel₀ ht.ne_zero
    rw [hl,he]
    ring
  have h₁ : l-v = a*(i*(z-v)-k*p) := by
    rw [hx,show y = c*v-a*p from rfl]
    linear_combination v*h1
  have h₂ : l-z = b*(j*(v-z)-k*q) := by
    rw [hx,he']
    linear_combination z*h1
  have h₃ : c*l-y = (a*b)*(i*q+j*p) := by
    calc
      _ = i*a*(c*z-y)+j*b*(c*v-y) := by rw [hx]; linear_combination y*h1
      _ = _ := by rw [show c*z-y = b*q by rw [he']; ring,show c*v-y = a*p by unfold y; ring]; ring
  refine ⟨⟨_,h₁⟩,⟨_,h₂⟩,?_,⟨(i*(z-v)-k*p)*(j*(v-z)-k*q)+t*(i*q+j*p),?_⟩⟩
  · refine ⟨i*q+j*p,?_⟩
    rw [hc,he,mul_assoc,← mul_sub,h₃]
    ring
  calc
    _ = (l-v)*(l-z)+(v+z)*l-(v*z+f) := by ring
    _ = (l-v)*(l-z)+t*(c*l-y) := by rw [hc,he]; ring
    _ = _ := by rw [h₁,h₂,h₃]; ring

theorem compose_valid {U V : K[X]} (hu : u.Monic) (hw : w.Monic) (hv : u ∣ v^2-f)
    (hz : w ∣ z^2-f) (h : Compose f u v w z U V) :
    U.Monic ∧ U ∣ V^2-f ∧ U.natDegree ≤ u.natDegree + w.natDegree := by
  obtain ⟨t,a,b,c,i,j,k,ht,rfl,rfl,hc,h1,rfl,hl⟩ := h
  have ha := ht.of_mul_monic_left hu
  have hb := ht.of_mul_monic_left hw
  refine ⟨ha.mul hb,(interpolate_product ht hv hz hc h1 hl).2.2.2,?_⟩
  rw [ha.natDegree_mul hb,ht.natDegree_mul ha,ht.natDegree_mul hb]
  omega

variable {A : Type*} [AddCommGroup A] {r : Fin 5 → K} {d : K}

/-- Multiplication of the two residual abscissas adds their descent vectors.
The common conjugate divisor occurs exactly twice. -/
theorem Character.composition (B : Character K A) (hr : Function.Injective r) (hd : d ≠ 0)
    {U V : K[X]} (hu : u.Monic) (hw : w.Monic)
    (hv : u ∣ v^2-polynomial r d) (hz : w ∣ z^2-polynomial r d)
    (h : Compose (polynomial r d) u v w z U V) :
    B.descent r d U = B.descent r d u + B.descent r d w := by
  have hm := (compose_valid hu hw hv hz h).2.1
  obtain ⟨t,a,b,c,i,j,k,ht,rfl,rfl,hc,h1,rfl,hl⟩ := h
  have ha := ht.of_mul_monic_left hu
  have hb := ht.of_mul_monic_left hw
  have he : B.descent r d t + B.descent r d t = 0 := funext fun _ => B.twice _
  rw [B.descent_mul hr hd ht ha hv,B.descent_mul hr hd ht hb hz,add_add_add_comm,
    he,zero_add,B.descent_mul hr hd ha hb hm]

end TwistCompatibility.Genus2.MumfordV6
