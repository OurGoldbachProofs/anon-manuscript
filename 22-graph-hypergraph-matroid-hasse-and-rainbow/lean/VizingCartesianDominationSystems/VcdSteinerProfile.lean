import VizingCartesianDominationSystems.VcdSurds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

def SixSide (x u y v d : ℝ) : Prop :=
  0 ≤ x ∧ x ≤ u ∧ u ≤ 1 ∧ 2 - x ≤ 3*d ∧ 3 - 2*u ≤ 4*d ∧
  x + v*(1-x) ≤ d ∧ y ≤ 1

theorem steiner_min {x u y v d : ℝ} (a : SixSide x u y v d) (b : SixSide y v x u d) :
    steinerConstant ≤ d := by
  obtain ⟨_,_,_,h1,_,h2,h3⟩ := a
  have h4 := b.2.2.1
  have h5 := b.2.2.2.2.1
  by_contra! hd
  have hx : 2-3*steinerConstant ≤ x := by linarith
  have hv : 3/2-2*steinerConstant ≤ v := by linarith
  have hu : 0 ≤ 1-(2-3*steinerConstant) := by linarith [steiner_between.1]
  nlinarith only [h2,hd,steiner_equation,
    mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr h4),mul_le_mul_of_nonneg_right hv hu]

theorem steiner_boundary :
    ∃ x u : ℝ, SixSide x u x u steinerConstant ∧
      2-x = 3*steinerConstant ∧ 3-2*u = 4*steinerConstant ∧
      x+u*(1-x) = steinerConstant := by
  let c := steinerConstant
  have hl : 1/2 < c := steiner_between.1
  have hh : c < 2/3 := steiner_between.2
  have h : (2-3*c)+(3/2-2*c)*(1-(2-3*c)) = c := by
    unfold c; nlinarith only [steiner_equation]
  refine ⟨2-3*c,3/2-2*c,?_,by change 2-(2-3*c) = 3*c; ring,?_,h⟩
  · change SixSide _ _ _ _ c
    unfold SixSide
    refine ⟨?_,?_,?_,?_,?_,h.le,?_⟩ <;> linarith
  · change 3-2*(3/2-2*c) = 4*c
    ring

end VizingCartesianDominationSystems
