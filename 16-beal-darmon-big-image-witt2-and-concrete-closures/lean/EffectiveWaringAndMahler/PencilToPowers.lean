import Mathlib
import EffectiveWaringAndMahler.QuarticPencil

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveWaringAndMahler.PencilToPowers

def parameters (p : ℚ) : Prop :=
  ∃ q t : ℚ, 153*q^2 = -779*p^2-206*p+80 ∧ 153*t^2 = 412*p^2-320*p-103

theorem conicImage {X Y : ℚ} (h : Y^2 = QuarticPencil.elkiesPolynomial X) :
    ∃ p, parameters p ∧
       (238*p-51)*(7*X-2)^2+34*(7*X-2)+(14*779*p+5221) = 0 := by
  let k := 7*X-2
  let D := 17*k^2+779
  have hd : D ≠ 0 := by unfold D;positivity
  let p := (51*k^2-34*k-5221)/(14*D)
  let q := (17*k^2+7558*k-779)/(42*D)
  let t := 14*Y/(3*D)
  refine ⟨p,⟨q,t,?_,?_⟩,?_⟩
  · unfold q p
    field_simp
    unfold D
    ring
  · unfold t p
    field_simp
    unfold D k
    unfold QuarticPencil.elkiesPolynomial at h
    ring_nf
    rw [h]
    ring
  · unfold p
    field_simp
    unfold D k
    ring

theorem manyParameters : {p | parameters p}.Infinite := by
  have hi := QuarticPencil.infiniteQuartic
  have hj := hi.image (f := fun x : ℚ => 7*x-2)
    (by intro x _ y _ h;dsimp at h;linarith)
  apply QuarticPencil.throughFiniteFibres hj
    (fun p => {k | (238*p-51)*k^2+34*k+(14*779*p+5221) = 0})
  · exact fun p => QuarticPencil.finiteQuadratic _ _ _ (Or.inr (by norm_num))
  · rintro _ ⟨X,⟨Y,h⟩,rfl⟩
    exact conicImage h

theorem conicIdentity (p q t : ℚ) (hq : 153*q^2 = -779*p^2-206*p+80)
    (ht : 153*t^2 = 412*p^2-320*p-103) :
    (p+q)^4+(p-q)^4+t^4 = 1 := by
  have eq1 : q^2 = (-779*p^2-206*p+80)/153 := by linarith
  have eq2 : t^2 = (412*p^2-320*p-103)/153 := by linarith
  calc
    _ = 2*p^4+12*p^2*q^2+2*(q^2)^2+(t^2)^2 := by ring
    _ = 1 := by rw [eq1,eq2];ring

def projected (p : ℚ) : Prop := ∃ r s t : ℚ, r ≠ 0 ∧ s ≠ 0 ∧ t ≠ 0 ∧
  r^4+s^4+t^4 = 1 ∧ r+s = 2*p

theorem manyNonzero : {p | projected p}.Infinite := by
  have h1 := QuarticPencil.finiteQuadratic 932 206 (-80) (Or.inl (by norm_num))
  have h2 := QuarticPencil.finiteQuadratic 412 (-320) (-103) (Or.inl (by norm_num))
  apply (manyParameters.sdiff (h1.union h2)).mono
  rintro p ⟨⟨q,t,hq,ht⟩,hn⟩
  have hne : q^2 ≠ p^2 := by
    intro he
    apply hn
    left
    change 932*p^2 + 206*p + -80 = 0
    linarith
  refine ⟨p+q,p-q,t,?_,?_,?_,conicIdentity _ _ _ hq ht,by ring⟩
  · intro h
    exact hne (by rw [show q = -p by linarith];ring)
  · intro h
    exact hne (by rw [show q = p by linarith])
  · intro h
    apply hn
    right
    change 412*p^2 + -320*p + -103 = 0
    rw [h] at ht
    linarith

end EffectiveWaringAndMahler.PencilToPowers

#print axioms EffectiveWaringAndMahler.PencilToPowers.conicImage
#print axioms EffectiveWaringAndMahler.PencilToPowers.manyParameters
#print axioms EffectiveWaringAndMahler.PencilToPowers.conicIdentity
#print axioms EffectiveWaringAndMahler.PencilToPowers.manyNonzero
