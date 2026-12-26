import AlgebraicLifting.MultiResultant.Corners
import AlgebraicLifting.Macaulay.Triangular

/-! A unimodular maximal minor with a minimal number of columns from a given row. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.MultiResultant

namespace Bi

open MvPolynomial Finset MixedVolume EffectiveNS.Biprojective

variable {d : Degrees}

open Matrix
open scoped Classical

variable {i j k : Fin 3}

def Pivot (i j k : Fin 3) (r : Rows d) (z : Cols d) : Prop :=
  (z.1 = i → low j k r ∨ high j k r) ∧
    ∀ s, depth j k r ≤ depth j k s →
      macaulay (endpoint d i j) s z = if s = r then 1 else 0

theorem pivot_low (hd : ∀ i l, 0 < d i l)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {r : Rows d} (hl : low j k r) :
    ∃ z, Pivot i j k r z := by
  have h0 := width_order d hij hik hjk 0
  have h1 := width_order d hij hik hjk 1
  have hx := hl.1
  have hy := hl.2
  let b : Fin (width d 0 - d i 0) × Fin (width d 1 - d i 1) :=
    (⟨r.1.val,by omega⟩,⟨r.2.val,by omega⟩)
  refine ⟨⟨i,b⟩,fun _ => Or.inl hl,fun s hs => ?_⟩
  have he : place (d := d) ⟨i,b⟩ 0 = r := by
    apply Prod.ext <;> apply Fin.ext <;> simp [place,b]
  have hn : place (d := d) ⟨i,b⟩ (Fin.last _,Fin.last _) ≠ s := by
    rintro rfl
    exact hs.not_gt (corner_descent hd hij hik hjk _ _ (Or.inl hl) (by simp [place,b,hl]))
  rw [column_corner,he,ite_eq_right hn,add_zero]
  simp only [@eq_comm _ r s]

theorem pivot_high (hd : ∀ i l, 0 < d i l)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {r : Rows d} (hh : high j k r)
    (hl : ¬low j k r) : ∃ z, Pivot i j k r z := by
  have h0 := width_order d hij hik hjk 0
  have h1 := width_order d hij hik hjk 1
  have hx := hh.1
  have hy := hh.2
  have hr := r.1.isLt
  have hs' := r.2.isLt
  let b : Fin (width d 0 - d i 0) × Fin (width d 1 - d i 1) :=
    (⟨r.1.val - d i 0,by omega⟩,⟨r.2.val - d i 1,by omega⟩)
  refine ⟨⟨i,b⟩,fun _ => Or.inr hh,fun s hs => ?_⟩
  have he : place (d := d) ⟨i,b⟩ (Fin.last _,Fin.last _) = r := by
    apply Prod.ext <;> apply Fin.ext <;> simp [place,b] <;> omega
  have hn : place (d := d) ⟨i,b⟩ 0 ≠ s := by
    rintro rfl
    exact hs.not_gt (corner_descent hd hij hik hjk _ _ (Or.inr hh) (by simp [place,b,hl]))
  rw [column_corner,he,ite_eq_right hn,zero_add]
  simp only [@eq_comm _ r s]

theorem pivot_exists (hd : ∀ i l, 0 < d i l)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (r : Rows d) :
    ∃ z, Pivot i j k r z := by
  by_cases hl : low j k r
  · exact pivot_low hd hij hik hjk hl
  by_cases hh : high j k r
  · exact pivot_high hd hij hik hjk hh hl
  have h0 := width_order d hij hik hjk 0
  have h1 := width_order d hij hik hjk 1
  have hr := r.1.isLt
  have hs' := r.2.isLt
  unfold low at hl
  unfold high at hh
  by_cases h : d j 0 ≤ r.1.val ∧ r.2.val + d j 1 < width d 1
  · let b : Fin (width d 0 - d j 0) × Fin (width d 1 - d j 1) :=
      (⟨r.1.val - d j 0,by omega⟩,⟨r.2.val,by omega⟩)
    refine ⟨⟨j,b⟩,fun he => (hij.symm he).elim,fun s _ => ?_⟩
    have he : place (d := d) ⟨j,b⟩ (Fin.last _,0) = r := by
      apply Prod.ext <;> apply Fin.ext <;> simp [place,b]; omega
    rw [column_first hij,he]
    simp only [@eq_comm _ r s]
  let b : Fin (width d 0 - d k 0) × Fin (width d 1 - d k 1) :=
    (⟨r.1.val,by omega⟩,⟨r.2.val - d k 1,by omega⟩)
  refine ⟨⟨k,b⟩,fun he => (hik.symm he).elim,fun s _ => ?_⟩
  have he : place (d := d) ⟨k,b⟩ (0,Fin.last _) = r := by
    apply Prod.ext <;> apply Fin.ext <;> simp [place,b]; omega
  rw [column_second hik hjk,he]
  simp only [@eq_comm _ r s]

theorem pivot_injective {c : Rows d → Cols d} (h : ∀ r, Pivot i j k r (c r)) :
    Function.Injective c := by
  have ht (r s : Rows d) (hrs : c r = c s) (hs : depth j k r ≤ depth j k s) : r = s := by
    have hr := (h r).2 _ hs
    rw [hrs,(h s).2 _ le_rfl,ite_eq_left rfl] at hr
    by_contra hne
    rw [ite_eq_right (Ne.symm hne)] at hr
    exact one_ne_zero hr
  intro r s hrs
  rcases le_total (depth j k r) (depth j k s) with h|h
  · exact ht _ _ hrs h
  exact (ht _ _ hrs.symm h).symm

theorem pivot_det {c : Rows d → Cols d} (h : ∀ r, Pivot i j k r (c r)) :
    ((macaulay (endpoint d i j)).submatrix id c).det = 1 := by
  rw [← det_one (n := Rows d) (R := ℤ)]
  apply Macaulay.triangular_det (depth j k)
  · intro r s he
    by_contra! hn
    have hne : r ≠ s := by rintro rfl; exact (lt_irrefl _ hn)
    exact he (((h s).2 r hn.le).trans (ite_eq_right hne))
  · intro r s he
    by_cases h' : r = s
    · rw [h']
    exact (he ((Matrix.one_apply).trans (ite_eq_right h'))).elim
  intro r s he
  exact ((h s).2 r he.ge).trans (Matrix.one_apply).symm

theorem triangular_minor (hd : ∀ i l, 0 < d i l)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ c : Rows d ↪ Cols d,
      (∑ r, if (c r).1 = i then 1 else 0) ≤ d j 0 * d k 1 + d k 0 * d j 1 ∧
      ((macaulay (endpoint d i j)).submatrix id c).det = 1 := by
  choose c h using pivot_exists hd hij hik hjk
  exact ⟨⟨c,pivot_injective h⟩,corner_count (c := c) (fun r => (h r).1),pivot_det h⟩

end Bi

end AlgebraicLifting.MultiResultant
