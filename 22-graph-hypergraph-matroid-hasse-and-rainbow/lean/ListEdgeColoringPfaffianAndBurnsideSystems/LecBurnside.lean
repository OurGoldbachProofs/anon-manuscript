import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec

namespace Burnside

variable {G X : Type} [Group G] [MulAction G X] [Fintype G] [Fintype X]

def trace [DecidableEq X] (w : X → ℤ) (g : G) : ℤ :=
  ∑ x, if g • x = x then w x else 0

theorem sum_orbits (H : Type) [Group H] [Fintype H] [MulAction H X]
    (w : X → ℤ) (hw : ∀ (g : H) x, w (g • x) = w x)
    [Fintype (MulAction.orbitRel.Quotient H X)]
    [∀ x : X, Fintype (MulAction.orbit H x)] :
    ∑ x, w x = ∑ o : MulAction.orbitRel.Quotient H X,
      (Fintype.card (MulAction.orbit H o.out) : ℤ) * w o.out := by
  classical
  let e := MulAction.selfEquivSigmaOrbits H X
  rw [← e.symm.sum_comp w, Fintype.sum_sigma]
  refine Fintype.sum_congr _ _ fun o => ?_
  trans ∑ _ : MulAction.orbit H o.out, w o.out
  · refine Fintype.sum_congr _ _ fun x => ?_
    change w x.val = w o.out
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp x.property
    rw [← hg, hw]
  simp

variable [DecidableEq X]

theorem weighted (w : X → ℤ) (hw : ∀ (g : G) x, w (g • x) = w x)
    [Fintype (MulAction.orbitRel.Quotient G X)] :
    ∑ g : G, trace w g = (Fintype.card G : ℤ) *
      ∑ o : MulAction.orbitRel.Quotient G X, w o.out := by
  classical
  let u (x : X) := (Fintype.card (MulAction.stabilizer G x) : ℤ) * w x
  have hu (g : G) (x : X) : u (g • x) = u x := by
    have he : MulAction.orbitRel G X (g • x) x := ⟨g, rfl⟩
    dsimp [u]
    rw [hw, Fintype.card_congr (MulAction.stabilizerEquivStabilizerOfOrbitRel he).toEquiv]
  unfold trace
  rw [Finset.sum_comm]
  trans ∑ x, u x
  · refine Fintype.sum_congr _ _ fun x => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h : Fintype.card (MulAction.stabilizer G x) =
        (Finset.univ.filter fun g : G => g • x = x).card :=
      Fintype.card_subtype (fun g : G => g • x = x)
    rw [← h]
  rw [sum_orbits G u hu, Finset.mul_sum]
  refine Fintype.sum_congr _ _ fun o => ?_
  dsimp [u]
  rw [← mul_assoc, ← Nat.cast_mul, MulAction.card_orbit_mul_card_stabilizer_eq_card_group]

theorem trace_dvd (w : X → ℤ) (hw : ∀ (g : G) x, w (g • x) = w x) :
    (Fintype.card G : ℤ) ∣ ∑ g : G, trace w g := by
  classical
  exact ⟨_, weighted w hw⟩

theorem free_dvd (w : X → ℤ) (hw : ∀ (g : G) x, w (g • x) = w x)
    (hf : ∀ (g : G) (x : X), g • x = x → g = 1) :
    (Fintype.card G : ℤ) ∣ ∑ x, w x := by
  classical
  have h := trace_dvd w hw
  rw [Fintype.sum_eq_single (1 : G) (f := trace w)] at h
  · simpa [trace] using h
  intro g hg
  exact Finset.sum_eq_zero fun x _ => ite_eq_right (fun he => hg (hf g x he))

end Burnside

end Lec
