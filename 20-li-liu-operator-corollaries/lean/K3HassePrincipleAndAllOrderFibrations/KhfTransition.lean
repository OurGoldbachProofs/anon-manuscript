import K3HassePrincipleAndAllOrderFibrations.KhfCoverage
import K3HassePrincipleAndAllOrderFibrations.KhfQuaternionAzumaya

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace K3HassePrincipleAndAllOrderFibrations
namespace Sextic
open Surface
variable {R : Type*} [CommRing R] {a b c d e f w m n u v : R}

def Link (a b c d : R) : Prop := Nonempty (QAlg a b ≃ₐ[R] QAlg c d)

theorem Link.rev (h : Link a b c d) : Link c d a b :=
  h.map (fun i => i.symm)

theorem Link.comp (h : Link a b c d) (k : Link c d e f) : Link a b e f := by
  obtain ⟨i⟩ := h
  exact k.map (fun j => i.trans j)

theorem norm_of_factors {a d x y M : R} (hd : IsUnit d)
    (h : a*d = x^2 - M*y^2) : ∃ s t : R, a = d * (s^2 - M*t^2) := by
  obtain ⟨e,he⟩ := hd.exists_right_inv
  refine ⟨x*e,y*e,?_⟩
  calc
    a = a*(d*e)^2 := by rw [he,one_pow,mul_one]
    _ = _ := by linear_combination d * e^2 * h

theorem normLink (hb : IsUnit b) (hc : IsUnit c)
    (x y : R) (eq : b*c = x^2 - a*y^2) : Link a b a c := by
  obtain ⟨s,t,he⟩ := norm_of_factors hc eq
  rw [he] at hb
  obtain ⟨z,hz⟩ := (IsUnit.mul_iff.mp hb).2.exists_right_inv
  exact ⟨normChange s t z he hz⟩

theorem turn (ha : IsUnit a) (hb : IsUnit b) (hu : u = d^2-a*b) :
    Link a u b u := by
  have e := normLink (a := u) ha hb d 1 (by rw [hu]; ring)
  obtain ⟨i⟩ := e
  exact ⟨((QuaternionAlgebra.swapEquiv a u).trans i).trans
    (QuaternionAlgebra.swapEquiv u b)⟩

theorem jacobi (hw : w^2 = disc a b c d e f) :
    (d^2-a*b)*(e^2-a*c) = (a*f-d*e)^2 - a*w^2 := by
  rw [hw,disc]
  ring

theorem across (hu : IsUnit u) (hv : IsUnit v) (eu : u = d^2-a*b)
    (ev : v = e^2-a*c) (hw : w^2 = disc a b c d e f) : Link a u a v :=
  normLink hu hv _ _ (by rw [eu,ev]; exact jacobi hw)

theorem same (hm : IsUnit m) (hn : IsUnit n) (hu : u = d^2-a*b)
    (l : m = a ∨ m = b) (r : n = a ∨ n = b) : Link m u n u := by
  rcases l with rfl|rfl <;> rcases r with rfl|rfl
  · exact ⟨AlgEquiv.refl⟩
  · exact turn hm hn hu
  · exact (turn hn hm hu).rev
  · exact ⟨AlgEquiv.refl⟩

def pivot (a b d t : R) := a + 2*t*d + t^2*b
def test (a b c d e f t : R) :=
  pivot a b d t * ((e+t*f)^2 - pivot a b d t*c)

set_option maxHeartbeats 2000000 in
theorem difference (a b c d e f : R) :
    -25*test a b c d e f 0 + 48*test a b c d e f 1 - 36*test a b c d e f 2 +
    16*test a b c d e f 3 - 3*test a b c d e f 4 =
    24*(d*(e^2-a*c) + a*(e*f-d*c)) := by
  unfold test pivot
  ring

section
variable [IsLocalRing R]

theorem choosePivot (h : IsUnit (24:R)) (ha : ¬ IsUnit a)
    (hu : IsUnit (d^2-a*b)) (hv : IsUnit (e^2-a*c)) (f : R) :
    ∃ t, IsUnit (pivot a b d t) ∧ IsUnit ((e+t*f)^2 - pivot a b d t*c) := by
  let φ := IsLocalRing.residue R
  have unit (x : R) : φ x ≠ 0 ↔ IsUnit x := IsLocalRing.residue_ne_zero_iff_isUnit x
  have h0 : φ a = 0 := by by_contra u; exact ha ((unit a).mp u)
  have hd : φ d ≠ 0 := by
    have k := (unit _).mpr hu
    simpa [h0] using k
  have ht : φ (24*(d*(e^2-a*c) + a*(e*f-d*c))) ≠ 0 := by
    rw [map_mul,map_add,map_mul,map_mul,h0,zero_mul,add_zero]
    exact mul_ne_zero ((unit _).mpr h) (mul_ne_zero hd ((unit _).mpr hv))
  by_contra no
  have z (t : R) : φ (test a b c d e f t) = 0 := by
    by_contra he
    exact no ⟨t,IsUnit.mul_iff.mp ((unit _).mp he)⟩
  apply ht
  rw [← difference a b c d e f]
  simp only [map_add,map_sub,map_mul,z,mul_zero,add_zero,sub_zero]

set_option maxHeartbeats 1200000 in
theorem bridge (h : IsUnit (24:R)) (hm : IsUnit m) (hn : IsUnit n)
    (hu : IsUnit u) (hv : IsUnit v) (eu : u = d^2-a*b)
    (ev : v = e^2-a*c) (hw : w^2 = disc a b c d e f)
    (l : m = a ∨ m = b) (r : n = a ∨ n = c) : Link m u n v := by
  by_cases ha : IsUnit a
  · exact (same hm ha eu l (.inl rfl)).comp
      ((across hu hv eu ev hw).comp (same ha hn ev (.inl rfl) r))
  have mb : m = b := l.resolve_left (fun z => ha (z ▸ hm))
  have nc : n = c := r.resolve_left (fun z => ha (z ▸ hn))
  subst m n
  obtain ⟨t,ht,hj⟩ := choosePivot h ha (eu ▸ hu) (ev ▸ hv) f
  let A := pivot a b d t
  have p : u = (d+t*b)^2-A*b := by rw [eu]; unfold A pivot; ring
  have q : w^2 = disc A b c (d+t*b) (e+t*f) f := by rw [hw]; unfold A pivot disc; ring
  have s : (t*w)^2 = disc c A a (e+t*f) e (a+t*d) := by
    rw [mul_pow,hw]
    unfold A pivot disc
    ring
  exact (turn ht hm p).rev.comp ((across hu hj p rfl q).comp
    ((turn ht hn (d := e+t*f) rfl).comp
      (across hj hv (by rw [mul_comm c A]) (by rw [ev,mul_comm c a]) s)))

end

theorem slotAzumaya {l : R} (h : IsUnit (2:R)) (slot : Slot a b c u v l m n) :
    IsAzumaya R (QAlg m n) := quaternion_azumaya h slot.1 slot.2.1

end Sextic
end K3HassePrincipleAndAllOrderFibrations
