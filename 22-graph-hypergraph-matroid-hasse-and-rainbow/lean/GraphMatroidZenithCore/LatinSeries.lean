import GraphMatroidZenithCore.LatinDelta

/-! Multiplicative calculus on square-free coefficients. All series are ordinary
integer polynomials. The relation only compares coefficients that can contribute
to the all-one monomial. -/

noncomputable section
namespace GraphMatroidZenith
open Finset MvPolynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def LatinAgrees (P Q : LatinVars ι ℤ) : Prop :=
  ∀ D ≤ latinJ ι, P.coeff D = Q.coeff D

omit [DecidableEq ι] in
theorem latinJ_le {D : LatinBoard ι} : D ≤ latinJ ι ↔ ∀ e, D e ≤ 1 := by
  simp [Finsupp.le_def,latinJ_apply]

omit [DecidableEq ι] in
theorem LatinAgrees.mul {P Q R S : LatinVars ι ℤ}
    (h : LatinAgrees P Q) (h' : LatinAgrees R S) :
    LatinAgrees (P*R) (Q*S) := by
  classical
  intro D hd
  rw [coeff_mul,coeff_mul]
  apply sum_congr rfl
  intro u hu
  rw [← mem_antidiagonal.mp hu] at hd
  rw [h _ (le_trans (le_self_add) hd),h' _ (le_trans (le_add_self) hd)]

def latinBox (ι : Type*) [Fintype ι] [DecidableEq ι] : Finset (LatinBoard ι) :=
  (antidiagonal (latinJ ι)).image Prod.fst

theorem latinBox_mem {D : LatinBoard ι} : D ∈ latinBox ι ↔ D ≤ latinJ ι := by
  constructor
  · intro h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    rw [← mem_antidiagonal.mp hu]
    exact le_self_add
  · intro h
    exact mem_image.mpr ⟨(D,latinJ ι-D),mem_antidiagonal.mpr (add_tsub_cancel_of_le h),rfl⟩

def latinSeries {X : Type*} [Fintype X] (D : X → LatinBoard ι) (w : X → ℤ) : LatinVars ι ℤ :=
  ∑ x, monomial (D x) (w x)

omit [DecidableEq ι] [Fintype ι] in
theorem latinSeries_mul {X Y : Type*} [Fintype X] [Fintype Y]
    (D : X → LatinBoard ι) (E : Y → LatinBoard ι) (w : X → ℤ) (v : Y → ℤ) :
    latinSeries D w * latinSeries E v =
      latinSeries (fun t : X × Y => D t.1 + E t.2) (fun t => w t.1 * v t.2) := by
  unfold latinSeries
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  simp only [Finset.mul_sum,monomial_mul_monomial]

theorem latinSeries_box (w : LatinBoard ι → ℤ) {D : LatinBoard ι} (hd : D ≤ latinJ ι) :
    (latinSeries (fun t : ↥(latinBox ι) => t.val) (fun t => w t.val)).coeff D = w D := by
  unfold latinSeries
  rw [← sum_subtype (latinBox ι) (fun x => Iff.rfl) (fun x => monomial x (w x)), coeff_sum]
  simp only [coeff_monomial]
  rw [sum_ite_eq',ite_eq_left (latinBox_mem.mpr hd)]

def latinDPoly (p : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] : LatinVars ι ℤ :=
  latinSeries (fun t : ↥(latinBox ι) => t.val) (fun t => latinDetWeight p t.val)

def latinEPoly (p : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] : LatinVars ι ℤ :=
  C (Fintype.card ι : ℤ) * (latinX ι ℤ).det ^ p -
    C (((p-1).factorial : ℤ)^Fintype.card ι) * latinDPoly p ι

theorem latinDPoly_coeff (p : ℕ) {D : LatinBoard ι} (hd : D ≤ latinJ ι) :
    (latinDPoly p ι).coeff D = latinDetWeight p D :=
  latinSeries_box _ hd

theorem latinEPoly_coeff (p : ℕ) {D : LatinBoard ι} (hd : D ≤ latinJ ι) :
    (latinEPoly p ι).coeff D = latinDelta p D := by
  rw [latinEPoly,coeff_sub,coeff_C_mul,coeff_C_mul,latinDPoly_coeff p hd]
  rfl

theorem latinTwo_coeff (p : ℕ) {D : LatinBoard ι} (hd : D ≤ latinJ ι) :
    ((latinDPoly p ι)^2).coeff D =
      ∑ x ∈ latinAll ι, latinDetWeight p x.1 * latinDetWeight p x.2.1 *
        (if x.2.2 = latinJ ι-D then 1 else 0) := by
  rw [sq,coeff_mul]
  simp only [mul_ite,mul_one,mul_zero,← sum_filter]
  apply sum_bij (fun u _ => (u.1,u.2,latinJ ι-D))
  · intro u hu
    refine mem_filter.mpr ⟨(latinAll_mem _).mpr ?_,rfl⟩
    change u.1 + (u.2 + _) = _
    rw [← add_assoc,mem_antidiagonal.mp hu,add_tsub_cancel_of_le hd]
  · intro u _ v _ h
    exact Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1
  · rintro ⟨A,B,E⟩ h
    obtain ⟨ht,he⟩ := mem_filter.mp h
    change E = _ at he
    subst E
    have hs := (latinAll_mem _).mp ht
    change A + (B + _) = _ at hs
    rw [← add_assoc] at hs
    exact ⟨(A,B),mem_antidiagonal.mpr (add_right_cancel
      (hs.trans (add_tsub_cancel_of_le hd).symm)),rfl⟩
  · intro u hu
    rw [← mem_antidiagonal.mp hu] at hd
    rw [latinDPoly_coeff _ (le_trans le_self_add hd),latinDPoly_coeff _ (le_trans le_add_self hd)]

end GraphMatroidZenith
