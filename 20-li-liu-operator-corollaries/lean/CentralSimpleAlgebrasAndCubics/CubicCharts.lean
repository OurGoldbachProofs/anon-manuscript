import CentralSimpleAlgebrasAndCubics.CyclicUnramified
import CentralSimpleAlgebrasAndCubics.FamilyPadic
import CentralSimpleAlgebrasAndCubics.CasselsGuy
import CentralSimpleAlgebrasAndCubics.CasselsPadic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CentralSimpleAlgebrasAndCubics
namespace Cubic
open Eisen
open Cyclic

variable {p : ℕ} [Fact p.Prime]

theorem lift_root {r : ZMod p} (hp : p ≠ 3) (hr : IsPrimitiveRoot r 3) :
    ∃ w : ℤ_[p], PadicInt.toZMod w = r ∧ IsPrimitiveRoot w 3 := by
  let f : Polynomial ℤ_[p] := Polynomial.X^3 - 1
  let a : ℤ_[p] := r.val
  have ha : PadicInt.toZMod a = r := by simp [a]
  have df : f.derivative.aeval a = 3*a^2 := by simp [f, Polynomial.derivative_pow]
  have fv (z : ℤ_[p]) : f.aeval z = z^3-1 := by simp [f]
  have h3 : (3 : ZMod p) ≠ 0 := by simpa using prime_unit Nat.prime_three hp
  have hdf : ‖f.derivative.aeval a‖ = 1 := by
    rw [df,← PadicInt.isUnit_iff]
    by_contra h
    have h' := mod_zero.mpr h
    rw [map_mul,map_ofNat,map_pow,ha] at h'
    exact mul_ne_zero h3 (pow_ne_zero _ (hr.ne_zero (by decide))) h'
  have h : ‖f.aeval a‖ < ‖f.derivative.aeval a‖^2 := by
    rw [hdf,one_pow,← PadicInt.not_isUnit_iff,← mod_zero,fv,map_sub,map_pow,ha,
      hr.pow_eq_one,map_one,sub_self]
  obtain ⟨u,hu,hd,_⟩ := hensels_lemma (F := f) (a := a) h
  rw [hdf,← PadicInt.not_isUnit_iff,← mod_zero,map_sub,ha,sub_eq_zero] at hd
  rw [fv,sub_eq_zero] at hu
  refine ⟨u,hd,?_⟩
  have hn : u ≠ 1 := fun h => hr.ne_one (by decide) (by rw [← hd,h,map_one])
  rw [← orderOf_eq_prime hu hn]
  exact IsPrimitiveRoot.orderOf u

theorem roots_over_split (h : p%3=1) :
    ∃ w : ℤ_[p], IsPrimitiveRoot w 3 ∧ IsPrimitiveRoot (PadicInt.toZMod w) 3 := by
  obtain ⟨χ,hχ,h3⟩ := existsCubic p h
  obtain ⟨ρ,_⟩ := Eisen.residue (normJacobi hχ h3)
  have hr := root_prim (by omega : p ≠ 3) ρ
  obtain ⟨a,ha,e⟩ := lift_root (by omega) hr
  exact ⟨a,e,by rwa [ha]⟩

theorem local_primitive {a b c d : ℤ} (P : LocalPoint p a b c d) :
    ¬ (PadicInt.toZMod P.x = 0 ∧ PadicInt.toZMod P.y = 0 ∧
      PadicInt.toZMod P.z = 0 ∧ PadicInt.toZMod P.t = 0) := by
  simp only [mod_zero]
  have h := P.prim
  tauto

def Patch (a w f g : ℚ_[p]) : Prop :=
  (f ≠ 0 ∨ g ≠ 0) ∧
  (f ≠ 0 → Nonempty (Symbol a f w ≃ₐ[ℚ_[p]] Mat ℚ_[p])) ∧
  (g ≠ 0 → Nonempty (Symbol a g⁻¹ w ≃ₐ[ℚ_[p]] Mat ℚ_[p]))

lemma patch_units {w a f g : ℤ_[p]} (hp : p ≠ 3) (hr : IsPrimitiveRoot (PadicInt.toZMod w) 3)
    (hw : IsPrimitiveRoot w 3) (ha : PadicInt.toZMod a ≠ 0)
    (hu : PadicInt.toZMod f ≠ 0 ∨ PadicInt.toZMod g ≠ 0)
    {u v t : ℚ_[p]} (e : (f:ℚ_[p])*g = u^3+(a:ℚ_[p])*v^3+(a:ℚ_[p])^2*t^3-
      3*(a:ℚ_[p])*u*v*t) :
    Patch (a:ℚ_[p]) w f g := by
  have hw' : IsPrimitiveRoot (w:ℚ_[p]) 3 :=
    hw.map_of_injective (f := PadicInt.Coe.ringHom) (fun _ _ => PadicInt.coe_inj.mp)
  have nz {z : ℤ_[p]} (h : PadicInt.toZMod z ≠ 0) : (z:ℚ_[p]) ≠ 0 :=
    PadicInt.coe_ne_zero.mpr (fun a => h (by rw [a,map_zero]))
  rcases hu with h|h
  · obtain ⟨s⟩ := unit_split hp hr hw' ha h
    refine ⟨Or.inl (nz h),fun _ => ⟨s⟩,fun hg => ?_⟩
    obtain ⟨i⟩ := transition (nz ha) (nz h) hg hw' e
    exact ⟨i.symm.trans s⟩
  have hg := nz h
  have hg' : IsUnit g := by by_contra hn; exact h (mod_zero.mpr hn)
  obtain ⟨b,hb⟩ := hg'
  have hv : (↑(↑b⁻¹ : ℤ_[p]) : ℚ_[p]) = (g:ℚ_[p])⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← PadicInt.coe_mul,← hb,Units.inv_mul,PadicInt.coe_one]
  have hn : PadicInt.toZMod (↑b⁻¹ : ℤ_[p]) ≠ 0 := ((b⁻¹).isUnit.map PadicInt.toZMod).ne_zero
  have hs := unit_split hp hr hw' ha hn
  rw [hv] at hs
  refine ⟨Or.inr hg,fun hf => ?_,fun _ => hs⟩
  obtain ⟨i⟩ := transition (nz ha) hf hg hw' e
  exact ⟨i.trans hs.some⟩

end Cubic
end CentralSimpleAlgebrasAndCubics
