import GraphMatroidZenithCore.LatinBoard
import Mathlib.GroupTheory.Perm.Subgroup

/-! A reduced square has its first row and first column prescribed. -/

noncomputable section
namespace GraphMatroidZenith

open Finset MvPolynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev LatinArray (ι : Type*) := ι → Equiv.Perm ι

def LatinValid (P : LatinArray ι) : Prop :=
  ∀ j, Function.Bijective fun i => P i j

def LatinReduced (a : ι) (P : LatinArray ι) : Prop :=
  LatinValid P ∧ (∀ i, P i a = i) ∧ P a = 1

def latinParity (P : LatinArray ι) : ℤ :=
  ∏ i, ((P i).sign : ℤ)

open scoped Classical in
def latinSigned (a : ι) : ℤ := ∑ P : {P // LatinReduced a P}, latinParity P.val

open scoped Classical in
def latinTotal (ι : Type*) [Fintype ι] [DecidableEq ι] : ℤ :=
  ∑ P : {P : LatinArray ι // LatinValid P}, latinParity P.val

theorem latinValid_iff (P : LatinArray ι) :
    (∑ i, latinPerm (P i)) = latinJ ι ↔ LatinValid P := by
  constructor
  · intro h j
    apply Finite.surjective_iff_bijective.mp
    intro a
    have e := DFunLike.congr_fun h (a,j)
    rw [Finsupp.finsetSum_apply,latinJ_apply] at e
    obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero (e.trans_ne one_ne_zero)
    exact ⟨i,by simpa [latinPerm_apply] using hi⟩
  · intro h
    ext ⟨a,j⟩
    rw [Finsupp.finsetSum_apply,latinJ_apply]
    simp only [latinPerm_apply]
    let e := Equiv.ofBijective _ (h j)
    exact (e.sum_comp (fun x => if x = a then (1 : ℕ) else 0)).trans (by simp)

theorem latinMonomial_product (P : LatinArray ι) :
    (∏ i, (monomial (latinPerm (P i)) (↑((P i).sign : ℤ)) : LatinVars ι ℤ)) =
      monomial (∑ i, latinPerm (P i)) (latinParity P) := by
  have h (i : ι) :
      (monomial (latinPerm (P i)) (↑((P i).sign : ℤ)) : LatinVars ι ℤ) =
      C (↑((P i).sign : ℤ)) * monomial (latinPerm (P i)) 1 := by
    rw [C_mul_monomial,mul_one]
  simp_rw [h]
  rw [prod_mul_distrib, ← map_prod, ← monomial_sum_one,C_mul_monomial,mul_one]
  rfl

theorem latinActual : latinPower ℤ (Fintype.card ι) (latinJ ι) = latinTotal ι := by
  classical
  unfold latinPower
  rw [latinPerm_det,← card_univ,← prod_const,Fintype.prod_sum,coeff_sum]
  simp only [Int.cast_id]
  simp_rw [latinMonomial_product,coeff_monomial,latinValid_iff]
  rw [← sum_filter]
  exact (Finset.sum_subtype _ (by simp) _)

abbrev LatinPinned (a : ι) := {τ : Equiv.Perm ι // τ a = a}

theorem latinPinned_card (a : ι) [Fintype (LatinPinned a)] :
    Fintype.card (LatinPinned a) = (Fintype.card ι - 1).factorial := by
  classical
  let e : Equiv.Perm {i : ι // i ≠ a} ≃ LatinPinned a :=
    (Equiv.Perm.subtypeEquivSubtypePerm (fun i : ι => i ≠ a)).trans
      (Equiv.subtypeEquivRight (fun τ => by simp))
  rw [← Fintype.card_congr e, Fintype.card_perm]
  congr 1
  exact (Fintype.card_subtype_compl (fun i => i = a)).trans (by rw [Fintype.card_subtype_eq])

abbrev LatinRecipe (a : ι) := Equiv.Perm ι × LatinPinned a × {P // LatinReduced a P}

def latinBuild (a : ι) (x : LatinRecipe a) : {P : LatinArray ι // LatinValid P} :=
  ⟨fun i => x.2.2.val (x.1 i) * x.2.1.val,fun j =>
    (x.2.2.property.1 (x.2.1.val j)).comp x.1.bijective⟩

omit [Fintype ι] [DecidableEq ι] in
theorem latinRecode (a : ι) : Function.Bijective (latinBuild a) := by
  constructor
  · rintro ⟨r,t,P⟩ ⟨r',t',Q⟩ he
    have h (i : ι) : P.val (r i) * t.val = Q.val (r' i) * t'.val :=
      congrFun (congrArg Subtype.val he) i
    have hr : r = r' := by
      ext i
      have hu := Equiv.congr_fun (h i) a
      simpa only [Equiv.Perm.mul_apply,t.property,t'.property,P.property.2.1,Q.property.2.1] using hu
    subst r'
    have ht : t = t' := by
      apply Subtype.ext
      simpa only [Equiv.apply_symm_apply,P.property.2.2,Q.property.2.2,one_mul] using h (r.symm a)
    subst t'
    have hp : P = Q := by
      apply Subtype.ext
      funext i
      simpa only [Equiv.apply_symm_apply] using mul_right_cancel (h (r.symm i))
    rw [hp]
  · rintro ⟨P,hP⟩
    let r := Equiv.ofBijective _ (hP a)
    let t : LatinPinned a := ⟨P (r.symm a),r.apply_symm_apply a⟩
    let Q : LatinArray ι := fun i => P (r.symm i) * t.val⁻¹
    have hQ : LatinReduced a Q := by
      refine ⟨fun j => (hP (t.val⁻¹ j)).comp r.symm.bijective,?_,?_⟩
      · intro i
        have ht : t.val⁻¹ a = a := by
          rw [Equiv.Perm.inv_def,Equiv.symm_apply_eq]
          exact t.property.symm
        change P (r.symm i) (t.val⁻¹ a) = i
        rw [ht]
        exact r.apply_symm_apply i
      · exact mul_inv_cancel t.val
    refine ⟨(r,t,⟨Q,hQ⟩),?_⟩
    apply Subtype.ext
    funext i
    change P (r.symm (r i)) * t.val⁻¹ * t.val = P i
    rw [Equiv.symm_apply_apply,inv_mul_cancel_right]

theorem latinParity_build (a : ι) (hn : Even (Fintype.card ι)) (x : LatinRecipe a) :
    latinParity (latinBuild a x).val = latinParity x.2.2.val := by
  rcases x with ⟨r,t,P⟩
  have hs : (t.val.sign : ℤ)^Fintype.card ι = 1 := by
    rcases Int.units_eq_one_or t.val.sign with h|h
    · simp [h]
    · simp [h,hn.neg_one_pow]
  simp only [latinParity,latinBuild,map_mul,Units.val_mul,prod_mul_distrib,prod_const,
    card_univ,hs,mul_one]
  exact Equiv.prod_comp r (fun i => ((P.val i).sign : ℤ))

theorem latinNormalization (a : ι) (hn : Even (Fintype.card ι)) :
    latinPower ℤ (Fintype.card ι) (latinJ ι) =
      (Fintype.card ι).factorial * (((Fintype.card ι - 1).factorial : ℤ)) * latinSigned a := by
  classical
  rw [latinActual,latinTotal]
  let e := Equiv.ofBijective (latinBuild a) (latinRecode a)
  rw [← Equiv.sum_comp e]
  change (∑ x : LatinRecipe a, latinParity (latinBuild a x).val) = _
  simp only [latinParity_build a hn,Fintype.sum_prod_type,sum_const,card_univ,
    Fintype.card_perm,latinPinned_card,nsmul_eq_mul]
  rw [mul_assoc]
  rfl

end GraphMatroidZenith
