import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace HigherAndOddCasselsTate
namespace Fiber
variable {A B Q : Type} [Group A] [Group B] [Group Q]

/-- The common quotient can be nonabelian. The subgroup must project
onto both factors. The kernels need not be central. -/
theorem lift (f : A →* Q) (g : B →* Q) (H : Subgroup (A × B))
    (left : ∀ a, ∃ b, (a,b) ∈ H) (right : ∀ b, ∃ a, (a,b) ∈ H)
    (agree : ∀ a b, (a,b) ∈ H → f a = g b)
    (coprime : Nat.Coprime (Nat.card f.ker) (Nat.card g.ker))
    (x : A) (y : B) : (x,y) ∈ H ↔ f x = g y := by
  refine ⟨agree x y, fun h => ?_⟩
  obtain ⟨v,hv⟩ := left x
  have hy : v⁻¹*y ∈ g.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,← h,agree _ _ hv,inv_mul_cancel]
  obtain ⟨u,hu⟩ := right (v⁻¹*y)
  have hx : u ∈ f.ker := (agree _ _ hu).trans hy
  obtain ⟨n,nx,ny⟩ := Nat.chineseRemainder coprime 0 1
  have e : (u,v⁻¹*y)^n = (1,v⁻¹*y) := by
    have a := pow_eq_pow_of_modEq nx (orderOf_dvd_iff_pow_eq_one.mp
      (f.ker.orderOf_dvd_natCard hx))
    have b := pow_eq_pow_of_modEq ny (orderOf_dvd_iff_pow_eq_one.mp
      (g.ker.orderOf_dvd_natCard hy))
    rw [Prod.pow_def,a,b,pow_zero,pow_one]
  have s := H.mul_mem hv (H.pow_mem hu n)
  rwa [e,Prod.mk_mul_mk,mul_one,mul_inv_cancel_left] at s

theorem two_three (f : A →* Q) (g : B →* Q) (H : Subgroup (A × B))
    (left : ∀ a, ∃ b, (a,b) ∈ H) (right : ∀ b, ∃ a, (a,b) ∈ H)
    (agree : ∀ a b, (a,b) ∈ H → f a = g b)
    (i j : ℕ) (ha : Nat.card f.ker = 2^i) (hb : Nat.card g.ker = 3^j)
    (x : A) (y : B) : (x,y) ∈ H ↔ f x = g y := by
  apply lift f g H left right agree
  rw [ha,hb]
  exact ((by decide : Nat.Coprime 2 3).pow_left i).pow_right j

theorem character_wall (p : ℕ) (a : Bool)
    (two : a = decide (p % 3 = 1)) (three : a = false) (split : p % 3 = 1) :
    False := by simp [three,split] at two

theorem entangled :
    (∀ a : ZMod 2, ∃ b : ZMod 2 × ZMod 3, a = b.1) ∧
    (∀ b : ZMod 2 × ZMod 3, ∃ a : ZMod 2, a = b.1) ∧
    ¬ ∃ b : ZMod 2 × ZMod 3, (0 : ZMod 2) = b.1 ∧ b.1 = 1 := by
  exact ⟨fun a => ⟨(a,0),rfl⟩,fun b => ⟨_,rfl⟩,
    fun ⟨_,h,g⟩ => zero_ne_one (h.trans g)⟩

end Fiber

end HigherAndOddCasselsTate
