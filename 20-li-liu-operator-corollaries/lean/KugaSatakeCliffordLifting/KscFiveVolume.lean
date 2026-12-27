import KugaSatakeCliffordLifting.KscReflections
import KugaSatakeCliffordLifting.KscSpinFour

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace KugaSatakeCliffordLifting

open CliffordAlgebra
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {Q : QuadraticForm K V} {R : QuadraticForm K W}
variable (D : Orthogonal Q 4)

def axisUnit (i : Fin 5) := vu _ (D.regular i)

def volUnit : (CliffordAlgebra Q)ˣ :=
  axisUnit D 0 * axisUnit D 1 * (axisUnit D 2 * axisUnit D 3) * axisUnit D 4

theorem volGroup : volUnit D ∈ lipschitzGroup Q :=
  mul_mem (mul_mem (mul_mem (vectorIn _ _) (vectorIn _ _))
    (mul_mem (vectorIn _ _) (vectorIn _ _))) (vectorIn _ _)

theorem volValue : (volUnit D).val =
    ι Q (D.b 0) * ι Q (D.b 1) * (ι Q (D.b 2) * ι Q (D.b 3)) * ι Q (D.b 4) := rfl

theorem evenTimesVector (x : even Q) (v : V) :
    x.val * ι Q v ∈ evenOdd Q 1 := by
  have hx : x.val ∈ evenOdd Q 0 := x.property
  have e := SetLike.mul_mem_graded hx (ι_mem_evenOdd_one Q v)
  exact e

theorem oddPair (x y : CliffordAlgebra Q) (hx : x ∈ evenOdd Q 1) (hy : y ∈ evenOdd Q 1) :
    x*y ∈ even Q := by
  have e := SetLike.mul_mem_graded hx hy
  exact e

theorem volOdd : (volUnit D).val ∈ evenOdd Q 1 :=
  evenTimesVector (pair Q (D.b 0) (D.b 1) * pair Q (D.b 2) (D.b 3)) (D.b 4)

theorem moveBasis (i j : Fin 5) :
    ι Q (D.b i) * ι Q (D.b j) =
      (if i = j then (1:K) else -1) • (ι Q (D.b j) * ι Q (D.b i)) := by
  split
  · next e => rw [e,one_smul]
  · next e => rw [neg_one_smul,ι_mul_ι_comm_of_isOrtho (D.orth i j e)]

theorem commuteBasis (i : Fin 5) :
    (volUnit D).val * ι Q (D.b i) = ι Q (D.b i) * (volUnit D).val := by
  let a := fun j => ι Q (D.b j)
  rw [volValue]
  change a 0 * a 1 * (a 2 * a 3) * a 4 * a i = _
  have e (j) (x : CliffordAlgebra Q) : a j * (a i * x) =
      (if j = i then (1:K) else -1) • (a i * (a j * x)) := by
    rw [← mul_assoc,show a j * a i = _ from moveBasis D j i,smul_mul_assoc,mul_assoc]
  simp only [mul_assoc]
  rw [moveBasis D 4 i]
  change a 0 * (a 1 * (a 2 * (a 3 * (_ • (a i * a 4))))) = _
  rw [mul_smul_comm,e 3]
  simp only [← smul_assoc, mul_smul_comm, e 2, e 1, e 0]
  fin_cases i <;> norm_num [a]

theorem volCommutes (x : CliffordAlgebra Q) :
    (volUnit D).val * x = x * (volUnit D).val := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => exact (Algebra.commutes _ _).symm
  | add _ _ hx hy => rw [mul_add,add_mul,hx,hy]
  | ι_mul x v hx =>
    have h : (volUnit D).val * ι Q v = ι Q v * (volUnit D).val := by
      rw [← D.b.sum_repr v]
      simp only [map_sum,map_smul,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,
        commuteBasis]
    rw [← mul_assoc,h,mul_assoc,hx,mul_assoc]

theorem volReverse : reverse (volUnit D).val = (volUnit D).val := by
  let a := fun j => ι Q (D.b j)
  have e (i j k : Fin 5) (h : i ≠ k) (t : j ≠ k) : Commute (a i * a j) (a k) :=
    antiCommute (ι_mul_ι_comm_of_isOrtho (D.orth _ _ h)) (ι_mul_ι_comm_of_isOrtho (D.orth _ _ t))
  have hv := (e 0 1 2 (by decide) (by decide)).mul_right (e 0 1 3 (by decide) (by decide))
  have hw := (e 0 1 4 (by decide) (by decide)).mul_left (e 2 3 4 (by decide) (by decide))
  rw [volValue, reverse.map_mul,reverse.map_mul, reverse.map_mul,reverse.map_mul]
  simp only [reverse_ι]
  rw [ι_mul_ι_comm_of_isOrtho (D.orth 3 2 (by decide)),ι_mul_ι_comm_of_isOrtho (D.orth 1 0 (by decide)),
    neg_mul_neg,← hv.eq,hw.eq]

def dualVector : V →ₗ[K] even Q :=
  ((LinearMap.mulRight K (volUnit D).val).comp (ι Q)).codRestrict _
    (fun x => oddPair _ _ (ι_mem_evenOdd_one Q x) (volOdd D))

theorem dualVal (x : V) : (dualVector D x).val = ι Q x * (volUnit D).val := rfl

theorem dualFixed (x : V) : revE (dualVector D x) = dualVector D x := by
  apply Subtype.ext
  change reverse (dualVector D x).val = _
  rw [dualVal,reverse.map_mul,volReverse,reverse_ι,volCommutes]

end KugaSatakeCliffordLifting
