module
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Abel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdf

abbrev Bit := ZMod 2

variable {G V : Type} [Group G] [AddCommGroup V] [Module Bit V]

/-- Left crossed cocycles, with group elements acting on values. -/
def crossed (p : G →* (V ≃ₗ[Bit] V)) (u : G → V) :=
  ∀ a b, u (a*b) = u a + p a (u b)

def word (r t : G) := r*t*r⁻¹*t⁻¹

theorem commute_word (r t : G) : word r t * (t*r) = r*t := by
  unfold word
  group

theorem fixed_word {p : G →* (V ≃ₗ[Bit] V)} {r : G} (t : G)
    (hr : p r = 1) : p (word r t) = 1 := by
  simp [word,hr]

theorem difference {p : G →* (V ≃ₗ[Bit] V)} {u : G → V} (hu : crossed p u)
    {r : G} (t : G) (hr : p r = 1) :
    u (word r t) = u r - p t (u r) := by
  have e := congrArg u (commute_word r t)
  rw [hu,hu t,hu r,hr,fixed_word t hr] at e
  change u (word r t) + (u t + p t (u r)) = u r + u t at e
  suffices u (word r t) + (u t + p t (u r)) = (u r - p t (u r)) + (u t + p t (u r)) from add_right_cancel this
  rw [e]
  abel

theorem square_value {p : G →* (V ≃ₗ[Bit] V)} {u : G → V}
    (hu : crossed p u) (t : G) : u (t^2) = u t + p t (u t) := by
  rw [sq,hu]

/-- Evaluation of the cup primitive on a commutator which fixes the
first inertia value. The second cocycle need not take global invariants. -/
theorem cup_word {p : G →* (V ≃ₗ[Bit] V)} {u v : G → V}
    (hu : crossed p u) (B : LinearMap.BilinForm Bit V) (c : G → Bit)
    (dc : ∀ a b, c (a*b) = c a + c b + B (u a) (p a (v b)))
    (r t : G) (hr : p r = 1) (h : p t (u r) = u r) :
    c (word r t) = B (u r) (v t) + B (u t) (p t (v r)) := by
  have e := congrArg c (commute_word r t)
  rw [dc,dc t,dc r,difference hu _ hr,h,sub_self,hr] at e
  simp only [map_zero, LinearMap.zero_apply, add_zero] at e
  rw [eq_sub_iff_add_eq.mpr e]
  change c r + c t + B (u r) (v t) - (c t + c r + B (u t) (p t (v r))) = _
  rw [sub_eq_add_neg,CharTwo.neg_eq]
  calc
    _ = (c r + c r) + (c t + c t) + (B (u r) (v t) + B (u t) (p t (v r))) := by abel
    _ = _ := by simp [CharTwo.add_self_eq_zero]

theorem mixed {p : G →* (V ≃ₗ[Bit] V)} {u v : G → V}
    (hu : crossed p u) (B : LinearMap.BilinForm Bit V) (c : G → Bit)
    (dc : ∀ a b, c (a*b) = c a + c b + B (u a) (p a (v b)))
    (r t : G) (hr : p r = 1) (h : u r = 0) (hv : p t (v r) = v r) :
    c (word r t) = B (u t) (v r) := by
  rw [cup_word hu B c dc r t hr (by rw [h,map_zero]), hv, h, map_zero,
    LinearMap.zero_apply, zero_add]

theorem diagonal_twin {p : G →* (V ≃ₗ[Bit] V)} {u : G → V} (hu : crossed p u)
    (x y : G) (hx : p x = 1) (hy : u x = u y) : u (x*y) = 0 := by
  rw [hu,hx,hy]
  change u y + u y = 0
  simpa only [two_smul] using
    (show (2 : Bit) • u y = 0 by simp only [show (2 : Bit) = 0 by decide,zero_smul])

theorem prescribe_column (x y a b : Bit) :
    ∃ i j : Bit, x+i+j=a ∧ y+i=b := by
  exact ⟨b-y,a-(x+(b-y)),by abel,by abel⟩

end Qdf
