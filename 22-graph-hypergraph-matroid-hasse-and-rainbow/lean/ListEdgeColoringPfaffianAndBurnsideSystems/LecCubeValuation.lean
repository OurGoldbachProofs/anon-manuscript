import ListEdgeColoringPfaffianAndBurnsideSystems.LecTraceCases
import ListEdgeColoringPfaffianAndBurnsideSystems.LecPrimeDegree
import ListEdgeColoringPfaffianAndBurnsideSystems.LecClass
import ListEdgeColoringPfaffianAndBurnsideSystems.LecTraceSignTotal
import ListEdgeColoringPfaffianAndBurnsideSystems.LecTwinSum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec

namespace Layers
variable {p : ℕ} [Fact p.Prime]

theorem diagonal_value (ho : Odd p) :
    fixedSum (1 : F p) 1 1 =
      ((p-1).factorial : ℤ) * (p : ℤ)^2 * (Equiv.Perm.sign (reverseLayers p) : ℤ) *
        (Cyclic.total p)^2 := by
  classical
  rw [← encode_sum ho]
  unfold fixedSum
  simp_rw [all_diagonal]
  rw [← Finset.sum_filter, Finset.sum_subtype _ (fun c => Finset.mem_filter.trans
    (and_iff_right (Finset.mem_univ c)))]
  exact Fintype.sum_equiv (classification ho) _ _ fun c =>
    congrArg (fun z : SymmetricBoard p => weight z.val)
      ((classification ho).symm_apply_apply c).symm

noncomputable def massUnit (p : ℕ) [NeZero p] : ℤ :=
  ((p : ℤ)-1)^3 * ((p-1).factorial : ℤ) * (Equiv.Perm.sign (reverseLayers p) : ℤ) *
    (Cyclic.total p)^2

theorem massUnit_ne (hp : Odd p) : (massUnit p : ZMod p) ≠ 0 := by
  have fact : ((p-1).factorial : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, (Fact.out : Nat.Prime p).dvd_factorial]
    have := (Fact.out : Nat.Prime p).pos
    omega
  have sn : ((Equiv.Perm.sign (reverseLayers p) : ℤ) : ZMod p) ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (reverseLayers p)) with e | e <;> simp [e]
  simp only [massUnit, Int.cast_mul, Int.cast_pow, Int.cast_sub, Int.cast_natCast, Int.cast_one,
    ZMod.natCast_self, zero_sub]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    fact) sn) (pow_ne_zero _ (Cyclic.starter_unit hp))

theorem congruence (hp : Odd p) :
    (p : ℤ)^3 ∣ (∑ c : Board p, weight c) + (p : ℤ)^2 * massUnit p := by
  have h := burnside_cube hp
  rw [diagonal_value hp] at h
  unfold massUnit
  convert h using 1
  ring

theorem exact_ordered (hp : Odd p) :
    (p : ℤ)^2 ∣ (∑ c : Board p, weight c) ∧
    ¬ (p : ℤ)^3 ∣ (∑ c : Board p, weight c) := by
  have h := congruence hp
  constructor
  · exact (dvd_add_left (dvd_mul_right _ _)).mp ((pow_dvd_pow (p : ℤ) (by decide : 2 ≤ 3)).trans h)
  intro bad
  have he := (dvd_add_right bad).mp h
  rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero 2 (Nat.cast_ne_zero.mpr
    (Fact.out : Nat.Prime p).ne_zero))] at he
  exact massUnit_ne hp ((CharP.intCast_eq_zero_iff (ZMod p) p _).mpr he)

end Layers

end Lec
