import AlgebraicLifting.MultiResultant.Triangular

/-! An upper bound from the individual columns of a determinantal expansion.
Together with the split intersection this fixes every variable degree. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.MultiResultant

namespace Bi

open MvPolynomial Finset MixedVolume EffectiveNS.Biprojective

variable {d : Degrees}
open Matrix

def fullMinor (e : Rows d ↪ Cols d) : CoeffRing d :=
  ((macaulay (X : Index d → CoeffRing d)).submatrix id e).det

theorem minor_specialization (e : Rows d ↪ Cols d) (c : Index d → ℤ) :
    spec c (fullMinor e) = ((macaulay c).submatrix id e).det := by
  rw [fullMinor,RingHom.map_det_submatrix,map_macaulay]
  have he : spec c ∘ X = c := funext fun i => eval₂Hom_X' _ _ i
  rw [he]

theorem entry_degree (u : Index d) (s : Rows d) (z : Cols d) :
    (macaulay (X : Index d → CoeffRing d) s z).degreeOf u ≤
      if z.1 = u.1 then 1 else 0 := by
  rw [macaulay,of_apply]
  apply (degreeOf_sum_le _ _ _).trans
  refine Finset.sup_le fun f _ => ?_
  split
  · rw [degreeOf_X]
    split
    · next h => rw [show z.1 = u.1 from congrArg Sigma.fst h.symm,ite_eq_left rfl]
    exact Nat.zero_le _
  rw [degreeOf_zero]
  exact Nat.zero_le _

theorem minor_degree (u : Index d) (e : Rows d ↪ Cols d) :
    (fullMinor e).degreeOf u ≤ ∑ r, if (e r).1 = u.1 then 1 else 0 := by
  rw [fullMinor,det_apply']
  apply (degreeOf_sum_le _ _ _).trans
  refine Finset.sup_le fun σ _ => ?_
  rw [← map_intCast (C : ℤ →+* CoeffRing d)]
  apply (degreeOf_C_mul_le _ _ _).trans
  apply (degreeOf_prod_le _ _ _).trans
  exact sum_le_sum fun r _ => entry_degree u (σ r) (e r)

theorem degree_of_factor {p q : CoeffRing d} (hp : p ∣ q) (hq : q ≠ 0) (u : Index d) :
    p.degreeOf u ≤ q.degreeOf u := by
  obtain ⟨r,rfl⟩ := hp
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hq) (right_ne_zero_of_mul hq)]
  exact Nat.le_add_right _ _

theorem degree_upper (hd : ∀ i l, 0 < d i l) (i j k : Fin 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (q : CoeffRing d) (hq : ∀ e : Rows d ↪ Cols d, q ∣ fullMinor e) (f : Slot d i) :
    q.degreeOf ⟨i,f⟩ ≤ d j 0 * d k 1 + d k 0 * d j 1 := by
  obtain ⟨e,hc,hu⟩ := triangular_minor hd hij hik hjk
  have he : fullMinor e ≠ 0 := by
    intro hz
    rw [← minor_specialization,hz,map_zero] at hu
    exact zero_ne_one hu
  exact (degree_of_factor (hq e) he _).trans ((minor_degree _ _).trans hc)

theorem degree_exact (hd : ∀ i l, 0 < d i l) (i j k : Fin 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (f : Slot d i) :
    (resultant d (meets_of_pos hd)).degreeOf ⟨i,f⟩ = d j 0 * d k 1 + d k 0 * d j 1 :=
  le_antisymm (degree_upper hd i j k hij hik hjk _ (resultant_dvd_minor _) f)
    (degree_lower hd i j k hij hik hjk f)

theorem unit_value (hd : ∀ i l, 0 < d i l) (q : CoeffRing d)
    (hq : ∀ e : Rows d ↪ Cols d, q ∣ fullMinor e) :
    IsUnit (spec (endpoint d 0 1) q) := by
  obtain ⟨e,_,hu⟩ := triangular_minor hd (i := 0) (j := 1) (k := 2)
    (by decide) (by decide) (by decide)
  have h := map_dvd (spec (endpoint d 0 1)) (hq e)
  rw [minor_specialization,hu] at h
  exact isUnit_of_dvd_one h

end Bi

end AlgebraicLifting.MultiResultant
