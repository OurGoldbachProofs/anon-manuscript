import AlgebraicLifting.Ehrhart.Simplex

/-! Formal series, including the numerator reversal for complementary
half-open cells. The closed numerator is supported in degrees zero through m. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Ehrhart
open Finset Filter Topology
open scoped Pointwise

open Polynomial
variable {β ι : Type} [Fintype β] [Fintype ι]

theorem parts_series (h : ℤ) (hh : 0 ≤ h) {m : ℕ} (hm : Fintype.card β = m + 1) (t : ℕ) :
    PowerSeries.coeff t (PowerSeries.X ^ h.toNat *
      (PowerSeries.invOneSubPow ℝ (m+1)).val) =
        (Nat.card (Parts β ((t : ℤ) - h)) : ℝ) := by
  rw [PowerSeries.coeff_X_pow_mul',PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]
  split_ifs with he
  · rw [PowerSeries.coeff_mk,parts_card hm (by omega),
      show m + (t - h.toNat) = ((t : ℤ) - h + m).toNat by omega]
  let _ := parts_empty (β := β) (k := (t : ℤ)-h) (by omega)
  simp

namespace Frame
variable (F : Frame β ι) {v : β → ℝ}

def numerator (v : β → ℝ) : ℝ[X] :=
  ∑ y : F.Box v, X ^ y.val.1.toNat

theorem numerator_degree (hp : ∃ i, 0 < v i) :
    (F.numerator v).natDegree ≤ Fintype.card ι := by
  apply natDegree_sum_le_of_forall_le
  intro y _
  rw [natDegree_X_pow]
  have := F.box_bound hp y
  omega

theorem numerator_reflection (v : β → ℝ) {z : ℝ} (hz : z ≠ 0) :
    (F.numerator (-v)).eval z = z^(Fintype.card ι + 1) * (F.numerator v).eval z⁻¹ := by
  rw [numerator,numerator,eval_finsetSum,eval_finsetSum,mul_sum]
  symm
  apply Fintype.sum_equiv (F.opposite v)
  intro y
  rw [eval_pow,eval_pow,eval_X,eval_X,F.opposite_height,inv_pow,← div_eq_mul_inv,
    div_eq_iff (pow_ne_zero _ hz),← pow_add]
  have h := F.box_nonneg y
  have h' := F.box_nonneg (F.opposite v y)
  rw [F.opposite_height] at h'
  congr 1
  omega

theorem slice_series (hv : ∀ i, v i ≠ 0) :
    PowerSeries.mk (fun t => (Nat.card (F.Slice v t) : ℝ)) *
      (1 - PowerSeries.X) ^ (Fintype.card ι + 1) = (F.numerator v : PowerSeries ℝ) := by
  let U := PowerSeries.invOneSubPow ℝ (Fintype.card ι + 1)
  have h : PowerSeries.mk (fun t => (Nat.card (F.Slice v t) : ℝ)) =
      (F.numerator v : PowerSeries ℝ) * U.val := by
    ext t
    change _ = PowerSeries.coeff t (Polynomial.coeToPowerSeries.ringHom
      (∑ y : F.Box v, X ^ y.val.1.toNat) * _)
    rw [PowerSeries.coeff_mk,F.slice_card hv,Nat.cast_sum,map_sum,sum_mul,map_sum]
    apply sum_congr rfl
    intro y _
    rw [map_pow,show Polynomial.coeToPowerSeries.ringHom (X : ℝ[X]) = PowerSeries.X from Polynomial.coe_X]
    exact (parts_series y.val.1 (F.box_nonneg y) F.size t).symm
  rw [h,mul_assoc,← PowerSeries.invOneSubPow_inv_eq_one_sub_pow,U.val_inv,mul_one]

theorem simplex_series :
    PowerSeries.mk (fun t => (count F.simplex t : ℝ)) *
      (1 - PowerSeries.X) ^ (Fintype.card ι + 1) =
        (F.numerator (fun _ => 1) : PowerSeries ℝ) ∧
    (F.numerator (fun _ => 1)).natDegree ≤ Fintype.card ι := by
  let _ := F.vertices_exist
  refine ⟨?_,F.numerator_degree ⟨Classical.arbitrary β,one_pos⟩⟩
  simp_rw [← F.closed_count]
  exact F.slice_series (fun _ => one_ne_zero)

/-- Reflection on the rational generating functions away from their poles. -/
def generatingFunction (v : β → ℝ) (z : ℝ) :=
  (F.numerator v).eval z / (1 - z) ^ (Fintype.card ι + 1)

theorem generatingFunction_inv (v : β → ℝ) {z : ℝ} (hz : z ≠ 0) (hp : z ≠ 1) :
    F.generatingFunction v z⁻¹ = (-1 : ℝ)^(Fintype.card ι + 1) *
      F.generatingFunction (-v) z := by
  have he : 1 - z⁻¹ = -1 * (1 - z) / z := by field_simp; ring
  have hn : 1 - z ≠ 0 := sub_ne_zero.mpr hp.symm
  unfold generatingFunction
  rw [F.numerator_reflection v hz,he,div_pow,mul_pow]
  generalize Fintype.card ι + 1 = k
  have h : (-1 : ℝ)^k * (-1 : ℝ)^k = 1 := by rw [← mul_pow]; simp
  have ha : (-1 : ℝ)^k ≠ 0 := by positivity
  field_simp
  simp [← pow_mul,mul_comm k]

/-- The open-cone series starts at height one. -/
theorem open_series :
    PowerSeries.mk (fun t => if t = 0 then 0 else (count (interior F.simplex) t : ℝ)) *
      (1 - PowerSeries.X) ^ (Fintype.card ι + 1) =
        (F.numerator (-(fun _ => 1 : β → ℝ)) : PowerSeries ℝ) := by
  let v := -(fun _ => 1 : β → ℝ)
  have he (t : ℕ) : (if t = 0 then 0 else (count (interior F.simplex) t : ℝ)) =
      Nat.card (F.Slice v t) := by
    rcases Nat.eq_zero_or_pos t with rfl|ht
    · have : IsEmpty (F.Slice v 0) := by
        constructor
        intro x
        let _ := F.vertices_exist
        have h : (0 : ℝ) < ∑ i, F.coord (castGrid x.val) i :=
          sum_pos (fun i _ => (x.property.2 i).1.lt_of_ne (by
            intro hz
            have := (x.property.2 i).2 hz.symm
            norm_num [v] at this)) univ_nonempty
        rw [F.height] at h
        change 0 < (x.val.1 : ℝ) at h
        simp [x.property.1] at h
      simp
    rw [ite_eq_right ht.ne', F.interior_count ht]
  simp_rw [he]
  exact F.slice_series (fun i => by simp [v])

end Frame

end AlgebraicLifting.Ehrhart
