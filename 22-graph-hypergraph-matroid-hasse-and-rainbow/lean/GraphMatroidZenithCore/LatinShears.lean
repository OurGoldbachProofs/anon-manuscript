import GraphMatroidZenithCore.LatinSliceSum

/-! The full homogeneous forms, their extreme coefficients, and changes of coordinates. -/

noncomputable section
namespace GraphMatroidZenith
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def latinTwinShift (r : Equiv.Perm ι) : ↥(latinAll ι) ≃ ↥(latinAll ι) where
  toFun x := ⟨_,latinShift_mem r r x.val x.property⟩
  invFun x := ⟨_,latinShift_mem r.symm r.symm x.val x.property⟩
  left_inv x := by
    apply Subtype.ext
    simp only [latinShift]
    ext ⟨i,j⟩ <;> simp only [latinRename_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
  right_inv x := by
    apply Subtype.ext
    simp only [latinShift]
    ext ⟨i,j⟩ <;> simp only [latinRename_apply, Equiv.symm_symm, Equiv.apply_symm_apply]

theorem latinChart_change (p m h t : ℕ) (r : Equiv.Perm ι) (a : ι) (same : Bool) :
    latinChartCoeff p m h t (r a) same = latinChartCoeff p m h t a same := by
  have hr : (r.sign : ℤ) * (r.sign : ℤ) = 1 := by rw [← Units.val_mul,Int.units_mul_self]; rfl
  unfold latinChartCoeff
  simp_rw [latinChart_collect]
  rw [← Equiv.sum_comp r]
  refine sum_congr rfl fun b _ => ?_
  rw [← Equiv.sum_comp r]
  refine sum_congr rfl fun d _ => ?_
  simp only [sliceMask,Equiv.apply_eq_iff_eq]
  congr 1
  rw [← Equiv.sum_comp (latinTwinShift r)]
  refine sum_congr rfl fun x _ => ?_
  simp only [latinTwinShift,Equiv.coe_fn_mk,slice_move p h t r r hr]
  simp only [latinShift,latinPower_rename,hr,one_pow,one_mul]

def latinResidualCoeff (ι : Type*) [Fintype ι] [DecidableEq ι]
    (p m h t : ℕ) (same : Bool) :=
  ∑ a : ι, latinChartCoeff p m h t a same

variable {p m : ℕ} [Fact p.Prime]
local notation "I" => LatinIndex p 2 m

theorem latinResidual_five (hp : 5 ≤ p) (hm : m < p) (hm' : 2 ≤ m)
    (h t : ℕ) (same : Bool) :
    (p : ℤ)^5 ∣ latinResidualCoeff I p m h t same := by
  apply dvd_sum
  intro a _
  let i : Fin m := ⟨0,by omega⟩
  have hx := latinChart_five hp hm hm' i h t same
  have hr := latinChart_change p m h t (Equiv.swap (Sum.inr i) a) (Sum.inr i) same
  rw [Equiv.swap_apply_left] at hr
  rwa [hr]

theorem latinExtreme_five (hp : 5 ≤ p) (hm : m < p) (hm' : 2 ≤ m) :
    (p : ℤ)^5 ∣ latinResidualCoeff I p m (2*p) 0 true ∧
    (p : ℤ)^5 ∣ latinResidualCoeff I p m (2*p) (p-1) false :=
  ⟨latinResidual_five hp hm hm' _ _ _,latinResidual_five hp hm hm' _ _ _⟩

variable {R : Type*} [CommRing R]

/-- Homogenize the exceptional coordinates. The first column vector is written
with negative first entry on the affine chart, as is the second when present. -/
def latinResidual (p m : ℕ) [Fact p.Prime] (same : Bool) (x y z : Fin 2 → R) : R :=
  let N := if same then 2*p else 3*p-1
  let D := if same then 2*p else 2*p-1
  let E := if same then 0 else 2*p-1
  ∑ h ∈ range (2*p+1), ∑ t ∈ range (E+1),
    if h+t ≤ N ∧ N-(h+t) ≤ D then
      (latinResidualCoeff (LatinIndex p 2 m) p m h t same : R) *
      (x 0^h * x 1^(2*p-h) * (-y 0)^(N-(h+t)) * y 1^(D-(N-(h+t))) * (-z 0)^t * z 1^(E-t))
    else 0

theorem latinResidual_zero (hp : 5 ≤ p) (hm : m < p) (hm' : 2 ≤ m)
    (same : Bool) (x y z : Fin 2 → R) :
    (p : R)^5 ∣ latinResidual p m same x y z := by
  unfold latinResidual
  apply dvd_sum
  intro h _
  apply dvd_sum
  intro t _
  split <;> split <;> try exact dvd_zero _
  all_goals
    apply dvd_mul_of_dvd_left
    have h₁ := map_dvd (Int.castRingHom R) (latinResidual_five hp hm hm' h t same)
    simpa only [map_pow, map_natCast, Int.coe_castRingHom] using h₁

/-- In particular both elementary shears act trivially modulo the fifth power.
One can take the entries and the vector coordinates to be indeterminates. -/
theorem latinShear_five (hp : 5 ≤ p) (hm : m < p) (hm' : 2 ≤ m)
    (same : Bool) (g : Matrix (Fin 2) (Fin 2) R) (x y z : Fin 2 → R) :
    (p : R)^5 ∣ latinResidual p m same (g.mulVec x) (g.mulVec y) (g.mulVec z) -
      latinResidual p m same x y z :=
  dvd_sub (latinResidual_zero hp hm hm' _ _ _ _) (latinResidual_zero hp hm hm' _ _ _ _)

end GraphMatroidZenith
