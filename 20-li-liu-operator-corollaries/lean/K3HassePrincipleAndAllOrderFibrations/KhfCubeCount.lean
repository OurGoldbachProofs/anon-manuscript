import K3HassePrincipleAndAllOrderFibrations.KhfEisenCharacterJacobi

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace K3HassePrincipleAndAllOrderFibrations
namespace Selmer
open Eisen
variable {p : ℕ} [Fact p.Prime] {χ : MulChar (ZMod p) E}

def cubes (t : ZMod p) := (Finset.univ.filter fun x : ZMod p => x^3=t).card

theorem threeRoots (hp : p%3=1) (y : ZMod p) (ny : y ≠ 0) : cubes (y^3) = 3 := by
  have hd : 3 ∣ Nat.card (ZMod p)ˣ := by
    rw [Nat.card_units,Nat.card_eq_fintype_card,ZMod.card]; omega
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card' 3 hd
  let z := (u : ZMod p)
  have hz : IsPrimitiveRoot z 3 := IsPrimitiveRoot.coe_units_iff.mpr
    (IsPrimitiveRoot.iff_orderOf.mpr hu)
  have k := hz.pow_eq_one
  have n := hz.ne_one (by decide)
  have s : z^2+z+1=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr n)
    linear_combination k
  have t : z^2 ≠ 1 := hz.pow_ne_one_of_pos_of_lt (by decide) (by decide)
  have d : z ≠ z^2 := by
    intro h
    exact n (by linear_combination (z+1)*h + k)
  have e : (Finset.univ.filter fun x : ZMod p => x^3=y^3) = {y,z*y,z^2*y} := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
    have b : (x-y)*((x-z*y)*(x-z^2*y))=x^3-y^3 := by
      linear_combination (x-y)*(-x*y*s+y^2*k)
    rw [← sub_eq_zero,← b,mul_eq_zero,mul_eq_zero,sub_eq_zero,sub_eq_zero,sub_eq_zero]
  unfold cubes
  rw [e,Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,Finset.card_singleton]
  · simp [d,ny]
  · simp only [Finset.mem_insert,Finset.mem_singleton]
    exact fun h => h.elim (fun e => n (mul_right_cancel₀ ny (e.symm.trans (one_mul _).symm)))
      (fun e => t (mul_right_cancel₀ ny (e.symm.trans (one_mul _).symm)))

theorem third (k : χ^3=1) {t : ZMod p} (ht : t ≠ 0) : χ t ^ 3=1 := by
  have h := congrArg (fun ψ : MulChar (ZMod p) E => ψ t) k
  simpa only [pow_succ,pow_zero,one_mul,MulChar.mul_apply,MulChar.one_apply
    (isUnit_iff_ne_zero.mpr ht)] using h

theorem rootOfOne (h : χ ≠ 1) (k : χ^3=1) {t : ZMod p} (ht : t ≠ 0)
    (e : χ t=1) : ∃ y, y^3=t := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_monoid_generator (α := (ZMod p)ˣ)
  have ng : χ g ≠ 1 := by
    intro v
    apply h
    rw [MulChar.eq_one_iff]
    intro a
    obtain ⟨m,rfl⟩ := (Submonoid.mem_powers_iff ..).mp (hg a)
    rw [Units.val_pow_eq_pow_val,map_pow,v,one_pow]
  obtain ⟨m,f⟩ := (Submonoid.mem_powers_iff ..).mp (hg (Units.mk0 t ht))
  have eq : (g:ZMod p)^m=t := by simpa using congrArg Units.val f
  have dv : 3 ∣ m := by
    rw [← (orderOf_eq_prime_iff.mpr (And.intro (third k g.ne_zero) ng)),orderOf_dvd_iff_pow_eq_one,
      ← map_pow,eq,e]
  obtain ⟨j,rfl⟩ := dv
  exact ⟨g.val^j,by rw [← pow_mul,mul_comm,eq]⟩

theorem cubeWeight (hp : p%3=1) (h : χ ≠ 1) (k : χ^3=1) (t : ZMod p) :
    (cubes t:E) = 1+χ t+χ⁻¹ t := by
  by_cases ht : t=0
  · subst t
    have z : (Finset.univ.filter fun x : ZMod p => x^3=0) = {0} := by ext; simp
    simp only [cubes,z,Finset.card_singleton,Nat.cast_one,χ.map_zero,(χ⁻¹).map_zero,add_zero]
  have c : χ⁻¹ t = χ t ^ 2 := by rw [cubicInv k,pow_two,MulChar.mul_apply,pow_two]
  rw [c]
  by_cases v : χ t=1
  · obtain ⟨y,f⟩ := rootOfOne h k ht v
    have ny : y ≠ 0 := fun z => ht (by rw [← f,z];norm_num)
    rw [← f,threeRoots hp y ny,f,v]; norm_num
  have empty : cubes t = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have z := (Finset.mem_filter.mp hx).2
    exact v (by rw [← z,map_pow]; exact third k (fun e => ht (by rw [← z,e];norm_num)))
  rw [empty,Nat.cast_zero]
  apply mul_left_cancel₀ (sub_ne_zero.mpr v)
  linear_combination -third k ht
end Selmer

end K3HassePrincipleAndAllOrderFibrations
