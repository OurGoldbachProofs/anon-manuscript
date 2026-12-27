import TranscendentalK3AndEtaleBrauerObstructions.TkeQuaternionAzumaya

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Two additional unit charts at the simultaneous zeros of u and v.
Their coefficients are homogeneous of degree zero after dividing by x squared. -/

namespace TranscendentalK3AndEtaleBrauerObstructions
namespace Surface

variable {R : Type*} [CommRing R] {M u v x y z b c : R}

def boundaryForm (M u v x y z : R) : R :=
  (u+v)*v + (u+2*v)*u + 2*(x^2 + M*y*z)

def BoundaryChart (M u v x y z b : R) : Prop :=
  IsUnit x ∧ IsUnit b ∧ ∃ w : R, (w = z ∨ w = -z) ∧ b*x^2 = boundaryForm M u v x y w

def Atlas (M u v x y z b : R) : Prop := Chart u v b ∨ BoundaryChart M u v x y z b

theorem Atlas.unit (h : Atlas M u v x y z b) : IsUnit b := h.elim Chart.unit (fun e => e.2.1)

theorem atlas_azumaya (h₂ : IsUnit (2 : R)) (hm : IsUnit M) (h : Atlas M u v x y z b) :
    IsAzumaya R (QuaternionAlgebra R M 0 b) := quaternion_azumaya h₂ hm h.unit

theorem boundary_identity (h : On M u v x y z) {n d : R} (hn : n = u+v ∨ n = u+2*v)
    (hd : d = u ∨ d = v) :
    ∃ l r : R, n*d*boundaryForm M u v x y z = l^2 - M*r^2 := by
  unfold boundaryForm
  rcases hn with hn|hn <;> rcases hd with hd|hd <;> rw [hn,hd]
  · refine ⟨(u+v)*x+u*x,(u+v)*y-u*z,?_⟩
    linear_combination (u+v)^2 * h.1 + u^2 * h.2
  · refine ⟨(u+v)*v+x^2+M*y*z,x*(y+z),?_⟩
    linear_combination ((u+v)*(u+2*v)) * h.1 + (x^2-M*y^2) * h.2
  · refine ⟨(u+2*v)*u+x^2+M*y*z,x*(y+z),?_⟩
    linear_combination ((u+v)*(u+2*v)) * h.1 + (x^2-M*y^2) * h.2
  · refine ⟨(u+2*v)*x+v*x,(u+2*v)*y-v*z,?_⟩
    linear_combination (u+2*v)^2 * h.1 + v^2 * h.2

theorem boundary_chart_equiv (h : On M u v x y z) (hb : BoundaryChart M u v x y z b)
    (hc : Chart u v c) :
    Nonempty (QuaternionAlgebra R M 0 b ≃ₐ[R] QuaternionAlgebra R M 0 c) := by
  obtain ⟨hx,hu,w,hw,hb⟩ := hb
  obtain ⟨n,d,hn,hd,hun,_,hc⟩ := hc
  have h' : On M u v x y w := by
    rcases hw with rfl|rfl
    · exact h
    exact ⟨h.1,by rw [neg_sq,h.2]⟩
  obtain ⟨l,r,he⟩ := boundary_identity h' hn hd
  obtain ⟨t,ht⟩ := (hun.mul hx).exists_right_inv
  have eq : b = c * ((l*t)^2 - M*(r*t)^2) := by
    calc
      b = b*(n*x*t)^2 := by rw [ht,one_pow,mul_one]
      _ = c*(n*d*(b*x^2))*t^2 := by linear_combination -(b*n*x^2*t^2)*hc
      _ = _ := by rw [hb,he]; ring
  rw [eq] at hu
  obtain ⟨s,hs⟩ := (IsUnit.mul_iff.mp hu).2.exists_right_inv
  exact ⟨normChange (l*t) (r*t) s eq hs⟩

theorem atlas_chart_equiv (h : On M u v x y z) (hb : Atlas M u v x y z b) (hc : Chart u v c) :
    Nonempty (QuaternionAlgebra R M 0 b ≃ₐ[R] QuaternionAlgebra R M 0 c) :=
  hb.elim (fun e => chart_equiv h e hc) (fun e => boundary_chart_equiv h e hc)

theorem chart_scale (t : R) (ht : IsUnit t) (h : Chart u v b) : Chart (t*u) (t*v) b := by
  obtain ⟨n,d,hn,hd,hun,hud,hb⟩ := h
  refine ⟨t*n,t*d,?_,?_,ht.mul hun,ht.mul hud,?_⟩
  · rcases hn with he|he
    · left; rw [he]; ring
    right; rw [he]; ring
  · rcases hd with he|he <;> simp [he]
  rw [mul_left_comm,hb]

theorem atlas_scale (t : R) (ht : IsUnit t) (h : Atlas M u v x y z b) :
    Atlas M (t*u) (t*v) (t*x) (t*y) (t*z) b := by
  rcases h with h|⟨hx,hb,w,hw,he⟩
  · exact .inl (chart_scale t ht h)
  refine .inr ⟨ht.mul hx,hb,t*w,?_,?_⟩
  · rcases hw with he|he <;> simp [he]
  unfold boundaryForm at *
  linear_combination t^2 * he

end Surface
end TranscendentalK3AndEtaleBrauerObstructions
