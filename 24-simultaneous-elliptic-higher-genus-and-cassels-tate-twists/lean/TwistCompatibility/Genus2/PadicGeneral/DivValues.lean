import TwistCompatibility.Genus2.PadicGeneral.DivResultant

noncomputable section
namespace TwistCompatibility.Genus2.PadicGeneral.Mumford

open Polynomial Elliptic.Odd
open scoped Classical
local notation "SC" => Elliptic.Odd.Class
variable {p : ℕ} [Fact p.Prime] {r : Fin 5 → ℚ_[p]} {d x y : ℚ_[p]}
variable {u v w : ℚ_[p][X]}

/-- At a branch root, remove its simple linear factor and use the derivative. -/
def regular (r : Fin 5 → ℚ_[p]) (d : ℚ_[p]) (u : ℚ_[p][X]) (i : Fin 5) : ℚ_[p] :=
  if eval (r i) u = 0 then (-d * gap r i) * eval (r i) (derivative u) else eval (r i) u

def descent (r : Fin 5 → ℚ_[p]) (d : ℚ_[p]) (u : ℚ_[p][X]) (i : Fin 5) : SC :=
  cl ((-d) ^ u.natDegree * regular r d u i)

theorem regular_ne (hr : Function.Injective r) (hd : d ≠ 0)
    (h : u ∣ v ^ 2 - polynomial r d) (i : Fin 5) : regular r d u i ≠ 0 := by
  unfold regular
  split
  · exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hd) (gap_ne hr i))
      (simple_branch hr hd h i ‹_›)
  assumption

theorem ordinary (d : ℚ_[p]) (i : Fin 5) (he : eval (r i) u ≠ 0) :
    descent r d u i = cl (d ^ u.natDegree * u.resultant (X - C (r i))) := by
  rw [descent,regular,ite_eq_right he,linear_resultant,← mul_assoc,← mul_pow,mul_neg_one]

theorem regular_mul (hr : Function.Injective r) (hd : d ≠ 0)
    (h : u * w ∣ v ^ 2 - polynomial r d) (i : Fin 5) :
    regular r d (u*w) i = regular r d u i * regular r d w i := by
  by_cases hu : eval (r i) u = 0
  · have hw : eval (r i) w ≠ 0 := by
      intro he
      have hne := simple_branch hr hd h i (by rw [eval_mul,hu,zero_mul])
      apply hne
      rw [derivative_mul,eval_add,eval_mul,eval_mul,he,hu,mul_zero,zero_mul,zero_add]
    simp [regular,eval_mul,hu,hw,derivative_mul,mul_assoc]
  by_cases hw : eval (r i) w = 0
  · simp [regular,eval_mul,hu,hw,derivative_mul]
    ring
  simp [regular,eval_mul,hu,hw]

theorem descent_mul (hr : Function.Injective r) (hd : d ≠ 0)
    (hu : u.Monic) (hw : w.Monic) (h : u * w ∣ v ^ 2 - polynomial r d) :
    descent r d (u*w) = descent r d u + descent r d w := by
  funext i
  have hn := neg_ne_zero.mpr hd
  have ha := regular_ne hr hd ((dvd_mul_right _ _).trans h) i
  have hb := regular_ne hr hd ((dvd_mul_left _ _).trans h) i
  rw [Pi.add_apply,descent,regular_mul hr hd h,hu.natDegree_mul hw,pow_add,mul_mul_mul_comm]
  exact cl_mul (mul_ne_zero (pow_ne_zero _ hn) ha) (mul_ne_zero (pow_ne_zero _ hn) hb)

theorem linear (hr : Function.Injective r) (hd : d ≠ 0) (x : ℚ_[p]) :
    descent r d (X - C x) = kummer r d x := by
  funext i
  rw [descent,natDegree_X_sub_C,pow_one,regular,eval_sub,eval_X,eval_C,kummer]
  by_cases hi : x = r i
  · subst x
    rw [sub_self,ite_eq_left rfl,ite_eq_left rfl,derivative_sub,derivative_X,derivative_C,
      sub_zero,eval_one,mul_one,← mul_assoc,← pow_two,cl_mul (pow_ne_zero _ (neg_ne_zero.mpr hd))
      (gap_ne hr i),cl_square (pow_ne_zero _ (neg_ne_zero.mpr hd)) (IsSquare.sq _),zero_add,
      gap,cl_product _ _ (gap_ne hr i),Finset.sum_add_distrib,Finset.sum_const]
    have ht : (Finset.univ.erase i).card = 4 := by simp
    rw [ht,show 4 = (2:ℕ)+2 by rfl,add_smul,twice,zero_add]
  rw [ite_eq_right (sub_ne_zero.mpr (Ne.symm hi)),ite_eq_right hi,
    show -d * (r i-x) = d * (x-r i) by ring,cl_mul hd (sub_ne_zero.mpr hi)]

theorem eval_point (r : Fin 5 → ℚ_[p]) (d x : ℚ_[p]) :
    eval x (polynomial r d) = rhs r d x := by
  simp [polynomial,eval_prod,rhs]

theorem line_trace (hr : Function.Injective r) (hd : d ≠ 0) (hy : y^2 = rhs r d x) :
    ∑ i, descent r d (X-C x) i = 0 := by
  rw [linear hr hd]
  exact (factors hr hd hy).1

theorem ordinary_trace (hd : d ≠ 0) (hu : u.Monic) (h : u ∣ v ^ 2 - polynomial r d)
    (hn : ∀ i, eval (r i) u ≠ 0) : ∑ i, descent r d u i = 0 := by
  have ht : ∏ i, ((-d) ^ u.natDegree * eval (r i) u) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hd)) (hn i)
  simp only [descent,regular,hn,↓reduceIte]
  rw [← cl_product _ _ ht]
  exact cl_square ht (by rw [norm_product hd hu h]; exact IsSquare.sq _)

theorem zero_sum (hr : Function.Injective r) (hd : d ≠ 0)
    (hu : u.Monic) (h : u ∣ v ^ 2 - polynomial r d) : ∑ i, descent r d u i = 0 := by
  induction u using (measure (fun g : ℚ_[p][X] => g.natDegree)).wf.induction with
  | h u ih =>
    by_cases hn : ∀ i, eval (r i) u ≠ 0
    · exact ordinary_trace hd hu h hn
    push Not at hn
    obtain ⟨i,hi⟩ := hn
    obtain ⟨w,rfl⟩ := dvd_iff_isRoot.mpr (show IsRoot u (r i) from hi)
    have hm := monic_X_sub_C (r i)
    have hw := hm.of_mul_monic_left hu
    have ht : w.natDegree < ((X-C (r i))*w).natDegree := by
      rw [hm.natDegree_mul hw,natDegree_X_sub_C]
      omega
    rw [descent_mul hr hd hm hw h]
    simp only [Pi.add_apply,Finset.sum_add_distrib,line_trace hr hd (root_eq r d i),zero_add]
    exact ih w ht hw ((dvd_mul_left _ _).trans h)

end TwistCompatibility.Genus2.PadicGeneral.Mumford
