import AlonTarsiAndRotaBasisSystems.AtrDriskoWall
import Mathlib.Tactic.Abel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Atr.Shears

variable {p : ℕ} [Fact p.Prime] {A : Type*}

abbrev Plane (p : ℕ) (A : Type*) := ZMod p × ZMod p × A

def shear (p : ℕ) [Fact p.Prime] (A : Type*) : Equiv.Perm (Plane p A) where
  toFun x := (x.1 + x.2.1,x.2)
  invFun x := (x.1 - x.2.1,x.2)
  left_inv x := by simp
  right_inv x := by simp

theorem powers (p : ℕ) [Fact p.Prime] {W : Type*} (r : ℕ) (x : Plane p W) :
    (shear p W ^ r) x = (x.1 + r * x.2.1,x.2) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    simp [shear, add_mul, add_assoc]

theorem period (p : ℕ) [Fact p.Prime] (W : Type*) : shear p W ^ p = 1 := by
  ext x <;> simp [powers]

theorem shear_sign (hp : Odd p) (W : Type*) [Fintype W] [DecidableEq W] :
    Equiv.Perm.sign (shear p W) = 1 := by
  have h := congrArg Equiv.Perm.sign (period p W)
  rw [map_pow, map_one] at h
  rcases Int.units_eq_one_or (Equiv.Perm.sign (shear p W)) with h'|h'
  · exact h'
  rw [h', hp.neg_one_pow] at h
  contradiction

/-- An equivariant injection preserves each of the two orbit sizes. -/
theorem fixed_iff {g : Plane p A → Plane p A} (hg : Function.Injective g)
    (hc : Function.Commute g (shear p A)) (x : Plane p A) :
    (g x).2.1 = 0 ↔ x.2.1 = 0 := by
  have hf (y : Plane p A) : shear p A y = y ↔ y.2.1 = 0 := by
    obtain ⟨a,b,c⟩ := y
    simp [shear]
  rw [← hf, ← hf, ← hc x, hg.eq_iff]

/-- The free orbits are exactly the fibers of the last two components
away from the fixed hyperplane. -/
theorem orbit_tail {g : Plane p A → Plane p A} (hg : Function.Injective g)
    (hc : Function.Commute g (shear p A)) {x y : Plane p A}
    (h : (g x).2 = (g y).2) : x.2.1 = y.2.1 := by
  by_cases hz : (g y).2.1 = 0
  · rw [(fixed_iff hg hc x).mp (by rw [h]; exact hz), (fixed_iff hg hc y).mp hz]
  let t := ((g x).1 - (g y).1) / (g y).2.1
  have ht : g x = (shear p A ^ t.val) (g y) := by
    rw [powers, ZMod.natCast_zmod_val, show t * (g y).2.1 = _ from
      div_mul_cancel₀ ((g x).1 - (g y).1) hz, add_sub_cancel]
    exact Prod.ext rfl h
  rw [Equiv.Perm.coe_pow, ← hc.iterate_right t.val y, hg.eq_iff,
    ← Equiv.Perm.coe_pow, powers] at ht
  rw [ht]

variable [AddCommGroup A]

theorem shear_zero : shear p A 0 = 0 := by ext <;> simp [shear]

theorem shear_sub (x y : Plane p A) : shear p A (x-y) = shear p A x - shear p A y := by
  ext <;> simp [shear]
  abel

def diff (f : Equiv.Perm (Plane p A)) (x : Plane p A) := f x - x

theorem slide {f : Equiv.Perm (Plane p A)} (hf : Function.Injective (diff f))
    (hc : Function.Commute f (shear p A)) :
    Function.Injective (diff (f * shear p A)) := by
  have hgc : Function.Commute (diff f) (shear p A) := by
    intro x
    rw [diff, diff, hc x, shear_sub]
  intro x y h
  have ht : (diff f (shear p A x)).2 = (diff f (shear p A y)).2 := by
    exact (congrArg Prod.snd h : (diff (f * shear p A) x).2 = (diff (f * shear p A) y).2)
  have he : x.2.1 = y.2.1 := orbit_tail hf hgc (x := shear p A x) (y := shear p A y) ht
  apply (shear p A).injective
  apply hf
  refine Prod.ext ?_ ht
  have hx : (f (shear p A x)).1 - x.1 = (f (shear p A y)).1 - y.1 := congrArg Prod.fst h
  change (f (shear p A x)).1 - (x.1 + x.2.1) = (f (shear p A y)).1 - (y.1 + y.2.1)
  rw [← sub_sub, ← sub_sub, hx, he]

end Atr.Shears
