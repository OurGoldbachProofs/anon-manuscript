import BrauerManinLifting.Residues

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BrauerManinLifting
namespace Pairing
open Residues Module
variable {p : ℕ} [Fact p.Prime]

/-- Divisor computation when F splits and E remains inert. The local
norm valuations of y vanish modulo p. -/
theorem unramified (v : ZMod p → ZMod p) (h : ∀ i, v (i+1) = v i) :
    ∑ i, v i = 0 := by
  have eq : delta p v = 0 := by ext i; simp [delta,h]
  rw [invariant v _ eq]
  simp [moment]

theorem local_formula (t y z : ZMod p → ZMod p)
    (norms : ∀ i, y i = 0) (hilbert : ∀ i, z (i+1)-z i = y i-t i) :
    (∑ i, t i) = 0 ∧ (∑ i, z i) = moment t := by
  have e : delta p z = t := by
    ext i
    change z i - z (i+1) = t i
    rw [← neg_sub (z (i+1)),hilbert,norms,zero_sub,neg_neg]
  exact ⟨(exactness t).mp ⟨z,e⟩,invariant z t e⟩

theorem unique_value (t : ZMod p → ZMod p) (zero : ∑ i, t i = 0) (j : ZMod p) :
    (∃ z : ZMod p → ZMod p, delta p z = t ∧ ∑ i, z i = j) ↔ moment t = j := by
  obtain ⟨z,h⟩ := (exactness t).mpr zero
  constructor
  · rintro ⟨u,g,v⟩
    exact (invariant u t g).symm.trans v
  exact fun e => ⟨z,h,(invariant z t h).trans e⟩

theorem all_values (j : ZMod p) :
    ∃ t : ZMod p → ZMod p, (∑ i, t i) = 0 ∧
      ∀ z, delta p z = t → ∑ i, z i = j := by
  let t : ZMod p → ZMod p := fun i =>
    (if i = 1 then j else 0) - (if i = 0 then j else 0)
  have s : ∑ i, t i = 0 := by simp [t,Finset.sum_sub_distrib]
  refine ⟨t,s,fun z h => ?_⟩
  rw [invariant z t h]
  simp [moment,t,mul_sub,Finset.sum_sub_distrib]

theorem moving {I : Type} [Fintype I] (t z : I → ZMod p → ZMod p) (v : I)
    (norms : ∀ w, delta p (z w) = t w) (silent : ∀ w, w ≠ v → t w = 0) :
    (∑ w, ∑ i, z w i) = moment (t v) := by
  have e := fun w => invariant (z w) _ (norms w)
  simp only [e]
  rw [Fintype.sum_eq_single v (fun w h => by simp [silent w h,moment])]

/-- A nonzero measured value identifies a one-dimensional knot group. -/
theorem separates {H : Type} [AddCommGroup H] [Module (ZMod p) H]
    [FiniteDimensional (ZMod p) H] (h : finrank (ZMod p) H = 1)
    (f : H →ₗ[ZMod p] ZMod p) (x : H) (value : f x = 1) :
    Function.Bijective f ∧ ∀ y, f y = 0 ↔ y = 0 := by
  have sur : Function.Surjective f := by
    intro a
    exact ⟨a • x,by simp [value]⟩
  have e := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_self,h] at e
  have ker := Submodule.finrank_eq_zero.mp (show finrank (ZMod p) ↥f.ker = 0 by omega)
  have inj := LinearMap.ker_eq_bot.mp ker
  exact ⟨⟨inj,sur⟩,fun y => by rw [← LinearMap.mem_ker,ker,Submodule.mem_bot]⟩

/-- Negative unit logarithms in orbit order, using arithmetic Frobenius. -/
theorem cubic :
    let t : ZMod 3 → ZMod 3 := fun i =>
      -(if i = 0 then 88 else if i = 1 then 170 else 51)
    (∃ z, delta 3 z = t) ∧ ∀ z, delta 3 z = t → ∑ i, z i = 1 := by
  intro t
  have h : delta 3 (fun i => if i = 1 then 1 else 0) = t := by
    funext i
    unfold t
    revert i
    decide
  exact ⟨⟨_,h⟩,fun z hz => by rw [invariant z _ hz,← invariant _ _ h]; simp⟩

theorem biquadratic :
    (∃ z, delta 2 z = fun _ => 1) ∧ ∀ z, delta 2 z = (fun _ => 1) → ∑ i, z i = 1 := by
  refine ⟨⟨fun i => i,by funext i; revert i; decide⟩,fun z h => ?_⟩
  exact (invariant z _ h).trans witnesses.1

end Pairing

end BrauerManinLifting
