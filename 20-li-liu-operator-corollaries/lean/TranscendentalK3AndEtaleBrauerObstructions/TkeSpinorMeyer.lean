import TranscendentalK3AndEtaleBrauerObstructions.TkeSpinorHensel
import TranscendentalK3AndEtaleBrauerObstructions.TkeInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TranscendentalK3AndEtaleBrauerObstructions
namespace Meyer

open Polynomial Ternary

variable {p : ℕ} [Fact p.Prime]

theorem odd_residue (hp : p ≠ 2) {a b c : ℤ_[p]} (hb : IsUnit b) (hc : IsUnit c) :
    ∃ y z : ℤ_[p], PadicInt.toZMod (a+b*y^2+c*z^2) = 0 := by
  let f := PadicInt.toZMod (p := p)
  have h₁ : f b ≠ 0 := (IsUnit.map f hb).ne_zero
  have h₂ : f c ≠ 0 := (IsUnit.map f hc).ne_zero
  have hf : (C (f b) * X^2 + C (f a)).degree = 2 := by
    rw [degree_add_eq_left_of_degree_lt (lt_of_le_of_lt degree_C_le
      (by rw [degree_C_mul_X_pow _ h₁]; decide)),degree_C_mul_X_pow _ h₁]
    rfl
  have hg : (C (f c) * X^2).degree = 2 := by
    rw [degree_C_mul_X_pow _ h₂]
    rfl
  obtain ⟨u,v,he⟩ := FiniteField.exists_root_sum_quadratic hf hg
    (by rw [ZMod.card]; exact (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp)
  refine ⟨u.val,v.val,?_⟩
  simp only [eval_add,eval_mul,eval_pow,eval_X,eval_C] at he
  simp only [map_add,map_mul,map_pow,map_natCast,ZMod.natCast_zmod_val]
  rw [add_comm (PadicInt.toZMod a)]
  exact he

theorem odd_lift (hp : p ≠ 2) {a s : ℤ_[p]} (ha : IsUnit a)
    (hs : PadicInt.toZMod (a+s) = 0) : ∃ x : ℤ_[p], x ≠ 0 ∧ a*x^2+s = 0 := by
  obtain ⟨r,hr⟩ := ha.exists_right_inv
  let t := 1-r*(a+s)
  have h : PadicInt.toZMod t = 1 := by
    unfold t
    rw [map_sub,map_mul,map_one,hs,mul_zero,sub_zero]
  have ht : t ≠ 0 := by
    intro ht
    rw [ht,map_zero] at h
    exact zero_ne_one h
  have hn : ¬ IsUnit (1-t) := by
    rw [← mod_zero, map_sub,map_one,h,sub_self]
  obtain ⟨x,hx⟩ := root_lift (a := 1) (x := t) (by
    rw [one_pow,mul_one,PadicInt.isUnit_iff.mp (two_unit (p := p) hp),one_pow]
    exact PadicInt.not_isUnit_iff.mp hn)
  refine ⟨x,fun he ↦ ht (by rw [← hx, he]; ring),?_⟩
  rw [hx]
  unfold t
  linear_combination -(a+s)*hr

theorem dyadic_lift {a s : ℤ_[2]} (ha : IsUnit a)
    (hs : PadicInt.toZModPow 3 (a+s) = 0) : ∃ x : ℤ_[2], x ≠ 0 ∧ a*x^2+s = 0 := by
  obtain ⟨r,hr⟩ := ha.exists_right_inv
  let t := 1-r*(a+s)
  have h : PadicInt.toZModPow 3 t = 1 := by
    unfold t
    rw [map_sub,map_mul,map_one,hs,mul_zero,sub_zero]
  have ht : t ≠ 0 := by
    intro ht
    rw [ht,map_zero] at h
    exact zero_ne_one h
  obtain ⟨x,hx⟩ := dyadic_one h
  refine ⟨x,fun he ↦ ht (by rw [← hx, he]; ring),?_⟩
  rw [hx]
  unfold t
  linear_combination -(a+s)*hr

end Meyer
end TranscendentalK3AndEtaleBrauerObstructions
