import CondensedAnalytic.OperatorIdeals.C3GeoCount
import CondensedAnalytic.OperatorIdeals.C3Buckets

/-! A quadratic hash for an arbitrary family of triples. Empty buckets
and unequal fiber sizes are both allowed. -/

noncomputable section
open Finset CondensedAnalytic.OperatorIdeals.C3
namespace CondensedAnalytic.OperatorIdeals.Further
variable {p : ℕ} [Fact p.Prime]

abbrev Triple (p : ℕ) := Fin 3 → ZMod p

def eval (x : Triple p) (t : ZMod p) := x 2*t^2 + x 1*t + x 0

theorem collisions {x y : Triple p} (h : x ≠ y) :
    (univ.filter fun t => eval x t = eval y t).card ≤ 2 := by
  have he (t : ZMod p) : eval x t = eval y t ↔
      (x 2-y 2)*t^2 + (x 1-y 1)*t + (x 0-y 0) = 0 := by
    rw [← sub_eq_zero]
    unfold eval
    ring_nf
  rw [filter_congr (s := univ) (fun t _ => he t)]
  by_cases ha : x 2-y 2 = 0
  · simp only [ha,zero_mul,zero_add]
    by_cases hb : x 1-y 1 = 0
    · have hc : x 0-y 0 ≠ 0 := by
        intro hc
        apply h
        funext i
        fin_cases i
        · exact sub_eq_zero.mp hc
        · exact sub_eq_zero.mp hb
        · exact sub_eq_zero.mp ha
      simp [hb,hc]
    rw [card_filter,Quad.affine_count _ _ hb]
    decide
  exact Quad.two_roots _ _ _ ha

def coincidence (x y : Triple p) :=
  (p:ℝ)⁻¹ * ∑ t, if eval x t = eval y t then (1:ℝ) else 0

theorem remainder (x y : Triple p) :
    |(if x=y then 1 else (0:ℝ)) - coincidence x y| ≤ 2/(p:ℝ) := by
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  by_cases he : x = y
  · subst y
    simp [coincidence,ZMod.card,hp.ne']
    positivity
  have h : coincidence x y = ((univ.filter fun t => eval x t = eval y t).card : ℝ) / p := by
    rw [coincidence,div_eq_inv_mul]
    simp
  rw [ite_eq_right he,zero_sub,abs_neg,h,abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right (by exact_mod_cast collisions he) hp.le

theorem triple_cost {ι : Type} [Fintype ι] (f : ι → Triple p) :
    HalfCost (fun i j => if f i = f j then 1 else 0) (6*(Fintype.card ι:ℝ)*(p:ℝ)^2) := by
  let M := fun i j => coincidence (f i) (f j)
  let d := fun x y : Triple p => (if x = y then 1 else (0:ℝ)) - coincidence x y
  let D := fun i j => d (f i) (f j)
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hm : HalfCost M (1*((Fintype.card ι:ℝ)*(p:ℝ)^2)) := by
    have h := bucket_cost (fun t i => eval (f i) t)
      (fun t z j => if z = eval (f j) t then 1 else 0)
      zero_le_one (fun t z j => by split <;> norm_num)
    unfold bucket at h
    rw [ZMod.card] at h
    exact h.mono (by right; ring)
  have hd : HalfCost D (2*(Fintype.card ι:ℝ)*(p:ℝ)^2) := by
    have h := bucket_cost (fun (_ : Unit) i => f i)
      (fun _ z j => d z (f j)) (by positivity : 0 ≤ 2/(p:ℝ)) (fun _ z j => remainder z _)
    have he : bucket (fun (_ : Unit) i => f i) (fun _ z j => d z (f j)) = D := by
      ext i j
      simp [D,bucket]
    rw [he,show Fintype.card (Triple p) = p^3 by simp [Triple,ZMod.card]] at h
    apply h.mono
    simp only [Fintype.card_unit,Nat.cast_one,Nat.cast_pow]
    field_simp
    exact le_rfl
  have hi : (fun i j => if f i = f j then (1:ℝ) else 0) = M+D := by
    ext i j
    simp [M,D,d]
  rw [hi]
  exact (HalfCost.append zero_lt_one hm hd).mono (by right; ring)

end CondensedAnalytic.OperatorIdeals.Further
