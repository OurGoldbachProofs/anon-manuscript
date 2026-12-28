import Mathlib.GroupTheory.PGroup
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CernySynchronizingAndSpectralDescentSystems

variable {P X : Type} [Group P] [Fintype P] {p : ℕ} [Fact p.Prime]

def translatesNull (p : ℕ) (π : X → P) (S : Finset X) :
    AddSubgroup (P → ZMod p) where
  carrier := {z | ∀ h, ∑ s ∈ S, z (h * π s) = 0}
  zero_mem' := by intro h; simp
  add_mem' := by
    intro u v hu hv h
    simp only [Pi.add_apply, Finset.sum_add_distrib, hu h, hv h, add_zero]
  neg_mem' := by
    intro u hu h
    simp only [Pi.neg_apply, Finset.sum_neg_distrib, hu h, neg_zero]

theorem modular_rigidity (hp : IsPGroup p P) (π : X → P) (S : Finset X)
    (hs : ¬p ∣ S.card) (z : P → ZMod p)
    (hz : ∀ h, ∑ s ∈ S, z (h * π s) = 0) : z = 0 := by
  let U := translatesNull p π S
  let tr (g : P) (u : U) : U :=
    ⟨fun y => u.val (g⁻¹ * y), fun h => by
      simp only [← mul_assoc]
      exact u.property (g⁻¹*h)⟩
  let : MulAction P U := {
    smul := tr
    one_smul := fun x => Subtype.ext (funext fun i => by
      change x.val ((1 : P)⁻¹ * i) = _
      simp)
    mul_smul := fun g h x => Subtype.ext (funext fun i => by
      change x.val ((g*h)⁻¹ * i) = x.val (h⁻¹ * (g⁻¹ * i))
      rw [mul_inv_rev, mul_assoc]) }
  by_contra he
  obtain ⟨y,hy⟩ : ∃ y, z y ≠ 0 := by
    by_contra! h
    exact he (funext h)
  let emb : ZMod p →+ U := {
    toFun := fun c => ⟨fun y => c * z y, fun h => by
      rw [← Finset.mul_sum,hz h,mul_zero]⟩
    map_zero' := Subtype.ext (funext fun _ => zero_mul _)
    map_add' := fun _ _ => Subtype.ext (funext fun _ => add_mul _ _ _) }
  have hi : Function.Injective emb := by
    intro a b hab
    exact mul_right_cancel₀ hy (congrFun (congrArg Subtype.val hab) y)
  have hd := AddSubgroup.card_dvd_of_injective emb hi
  rw [Nat.card_eq_fintype_card (α := ZMod p), ZMod.card] at hd
  have h0 : (0 : U) ∈ MulAction.fixedPoints P U :=
    MulAction.mem_fixedPoints.mpr (fun _ => rfl)
  obtain ⟨u,hu,hne⟩ := hp.exists_fixed_point_of_prime_dvd_card_of_fixed_point U hd h0
  have hc (x : P) : u.val x = u.val 1 := by
    have eq := congrFun (congrArg Subtype.val (MulAction.mem_fixedPoints.mp hu x)) x
    change u.val (x⁻¹*x) = u.val x at eq
    simpa using eq.symm
  have hm := u.property (1 : P)
  simp only [hc, Finset.sum_const, nsmul_eq_mul] at hm
  have hn : (S.card : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hs
  have hz' := (mul_eq_zero.mp hm).resolve_left hn
  exact hne (Subtype.ext (funext fun x => ((hc x).trans hz').symm))

theorem integral_rigidity (hp : IsPGroup p P) (π : X → P) (S : Finset X)
    (hs : ¬p ∣ S.card) (z : P → ℤ)
    (hz : ∀ h, ∑ s ∈ S, z (h * π s) = 0) (y : P) : z y = 0 := by
  generalize ha : (z y).natAbs = n
  induction n using Nat.strong_induction_on generalizing z with
  | ind n ih =>
    by_contra hne
    have hm := modular_rigidity hp π S hs (fun x => (z x : ZMod p)) (fun h => by
      rw [← Int.cast_sum,hz h,Int.cast_zero])
    have hd (x : P) : (p : ℤ) ∣ z x :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun hm x)
    choose t ht using hd
    have hpos : 1 < p := (Fact.out : Nat.Prime p).one_lt
    have hn : (p : ℤ) ≠ 0 := by omega
    have hh (g : P) : ∑ s ∈ S, t (g * π s) = 0 := by
      apply mul_left_cancel₀ hn
      rw [Finset.mul_sum,mul_zero]
      simp only [← ht, hz g]
    have ht' : t y ≠ 0 := by intro h; exact hne (by rw [ht y,h,mul_zero])
    have hlt : (t y).natAbs < n := by
      rw [← ha, ht y,Int.natAbs_mul,Int.natAbs_natCast]
      simpa using Nat.mul_lt_mul_of_pos_right hpos (Int.natAbs_pos.mpr ht')
    exact ht' (ih _ hlt t hh rfl)

end CernySynchronizingAndSpectralDescentSystems
