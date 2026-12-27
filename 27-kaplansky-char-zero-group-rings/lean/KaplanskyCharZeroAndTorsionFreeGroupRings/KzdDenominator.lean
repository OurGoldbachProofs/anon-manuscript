import KaplanskyCharZeroAndTorsionFreeGroupRings.KzdPrimitive
import Mathlib.Data.Rat.Cast.CharZero

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace KaplanskyCharZeroAndTorsionFreeGroupRings

variable {G : Type*} [Group G]

noncomputable def ratIn (G : Type*) [Group G] :=
  MonoidAlgebra.mapRingHom G (Int.castRingHom ℚ)

theorem ratInInjective : Function.Injective (ratIn G) := by
  intro a b h
  ext g
  exact Int.cast_injective (α := ℚ) (congrArg (fun v => v.coeff g) h)

theorem denominator (a : MonoidAlgebra ℚ G) :
    ∃ n : ℕ, ∃ b : MonoidAlgebra ℤ G, n ≠ 0 ∧ ratIn G b = n • a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => exact ⟨1,0,one_ne_zero,by simp⟩
  | add a b ha hb =>
    obtain ⟨m,u,hmu,hu⟩ := ha
    obtain ⟨n,v,hnv,hv⟩ := hb
    refine ⟨n*m,n • u + m • v,Nat.mul_ne_zero hnv hmu,?_⟩
    rw [map_add, map_nsmul, map_nsmul, hu, hv, smul_add, ← mul_smul, ← mul_smul,
      Nat.mul_comm m]
  | single g r =>
    refine ⟨r.den, MonoidAlgebra.single g r.num, r.den_ne_zero, ?_⟩
    rw [ratIn, MonoidAlgebra.mapRingHom_single, ← Nat.cast_smul_eq_nsmul ℚ,
      MonoidAlgebra.smul_single, smul_eq_mul, mul_comm]
    have p := Rat.num_div_den r
    exact congrArg _ ((div_eq_iff (by exact_mod_cast r.den_ne_zero : (r.den : ℚ) ≠ 0)).mp p)

theorem integralFromResidue {p : ℕ} (hp : 1 < p) (dom : NoZeroDivisors (MonoidAlgebra (ZMod p) G)) :
    NoZeroDivisors (MonoidAlgebra ℤ G) := by
  let := scaleCancel (G := G)
  constructor
  intro a b eq
  by_contra! h
  obtain ⟨u,m,hm,rfl,hu⟩ := primitiveAt h.1 hp
  obtain ⟨v,n,hn,rfl,hv⟩ := primitiveAt h.2 hp
  rw [smul_mul_assoc, mul_smul_comm, ← mul_smul] at eq
  have z : u*v=0 := nsmul_right_injective (Nat.mul_ne_zero hm hn)
    (eq.trans (smul_zero _).symm)
  exact mul_ne_zero hu hv (by rw [← map_mul, z, map_zero])

theorem rationalFromIntegral (dom : NoZeroDivisors (MonoidAlgebra ℤ G)) :
    NoZeroDivisors (MonoidAlgebra ℚ G) := by
  constructor
  intro a b h
  obtain ⟨m,u,hm,hu⟩ := denominator a
  obtain ⟨n,v,hn,hv⟩ := denominator b
  have z : u*v=0 := ratInInjective (by
    rw [map_mul, hu, hv, smul_mul_assoc, mul_smul_comm, h, smul_zero, smul_zero, map_zero])
  rcases eq_zero_or_eq_zero_of_mul_eq_zero z with rfl|rfl
  · left
    rw [map_zero, ← Nat.cast_smul_eq_nsmul ℚ] at hu
    exact (smul_eq_zero.mp hu.symm).resolve_left (by exact_mod_cast hm)
  · right
    rw [map_zero, ← Nat.cast_smul_eq_nsmul ℚ] at hv
    exact (smul_eq_zero.mp hv.symm).resolve_left (by exact_mod_cast hn)

end KaplanskyCharZeroAndTorsionFreeGroupRings
