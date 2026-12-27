import ListEdgeColoringPfaffianAndBurnsideSystems.LecCirculant
import ListEdgeColoringPfaffianAndBurnsideSystems.LecDifferences
import ListEdgeColoringPfaffianAndBurnsideSystems.LecSkewUniversal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Circulant


variable {p m : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

theorem skew_sum (ho : Odd p) (w : ZMod p → R) (hz : w 0 = 0) (hw : ∀ x, w (-x) = -w x) :
    ∑ x, w x = 0 := by
  rw [← Equiv.sum_comp (Cyclic.index ho) w, Fintype.sum_option, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Cyclic.index, Equiv.ofBijective_apply, Cyclic.reps, hz, hw,
    neg_add_cancel, Finset.sum_const_zero, add_zero]

def paired (e : Skew.Slots m ≃ NZ p) (w : ZMod p → R) :=
  (cofactor w).submatrix e e

theorem skew_paired (e : Skew.Slots m ≃ NZ p) (w : ZMod p → R)
    (hz : w 0 = 0) (hw : ∀ x, w (-x) = -w x) : Skew.Alternating (paired e w) := by
  constructor
  · intro x
    change w ((e x).val - (e x).val) = 0
    rw [sub_self,hz]
  intro x y
  change w ((e x).val - (e y).val) = -w ((e y).val - (e x).val)
  rw [← neg_sub,hw]

variable [CharP R p]

def slope (w : ZMod p → R) : R :=
  2 * ∑ i : Cyclic.Half p, ι R p i.val * w i.val

theorem skew_moment (ho : Odd p) (w : ZMod p → R) (hw : ∀ x, w (-x) = -w x) :
    (∑ a, (a.val : R) * w a) = slope w := by
  simp only [← cast_val]
  rw [← Equiv.sum_comp (Cyclic.index ho) (fun a => ι R p a * w a),
    Fintype.sum_option, Fintype.sum_prod_type, slope, Finset.mul_sum]
  simp only [Fintype.sum_bool, Cyclic.index, Equiv.ofBijective_apply, Cyclic.reps, hw, map_neg,
    map_zero, zero_mul, zero_add, neg_mul_neg, two_mul]

variable [IsDomain R]

theorem skew_det (ho : Odd p) (w : ZMod p → R)
    (hz : w 0 = 0) (hw : ∀ x, w (-x) = -w x) :
    (cofactor w).det = slope w ^ (p-1) := by
  rw [cofactor_det _ (skew_sum ho w hz hw), skew_moment ho w hw]

theorem skew_pf (ho : Odd p) (e : Skew.Slots m ≃ NZ p) (w : ZMod p → R)
    (hz : w 0 = 0) (hw : ∀ x, w (-x) = -w x) :
    Skew.raw (paired e w) ^ 2 =
      ((2 ^ m * (m.factorial : R)) * slope w ^ ((p-1)/2)) ^ 2 := by
  have h2 : (p - 1) / 2 * 2 = p - 1 := by
    obtain ⟨k,hk⟩ := ho
    omega
  rw [Skew.raw_sq (skew_paired e w hz hw), paired, Matrix.det_submatrix_equiv_self,
    skew_det ho w hz hw, mul_pow _ (slope w ^ _) _, ← pow_mul (slope w), h2]

end Lec.Circulant

