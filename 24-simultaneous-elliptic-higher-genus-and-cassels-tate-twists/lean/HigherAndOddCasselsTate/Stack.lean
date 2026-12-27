import HigherAndOddCasselsTate.Pfaffian
import HigherAndOddCasselsTate.Laurent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace HigherAndOddCasselsTate
namespace Stack
open Matrix Polynomial
noncomputable section

variable {I J L R : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] [CommRing R]

def pencil (P A : Matrix I I R) (B : Matrix I J R) (E : Matrix J I R) (D : Matrix J J R) :=
  fromBlocks (P.map C + (X : R[X]) • A.map C) ((X : R[X]) • B.map C)
    ((X : R[X]) • E.map C) ((X : R[X]) • D.map C)

def reduced (P A : Matrix I I R) (B : Matrix I J R) (E : Matrix J I R) (D : Matrix J J R) :=
  fromBlocks (P.map C + (X : R[X]) • A.map C) ((X : R[X]) • B.map C) (E.map C) (D.map C)

theorem factor (P A : Matrix I I R) (B : Matrix I J R) (E : Matrix J I R)
    (D : Matrix J J R) :
    (pencil P A B E D).det = X ^ Fintype.card J * (reduced P A B E D).det := by
  let v : I ⊕ J → R[X] := Sum.elim (fun _ => 1) (fun _ => X)
  have h : pencil P A B E D = diagonal v * reduced P A B E D := by
    ext i j
    rw [diagonal_mul]
    cases i <;> cases j <;> simp [pencil,reduced,v]
  rw [h,det_mul,det_diagonal,Fintype.prod_sum_type]
  simp [v]

theorem leading (P A : Matrix I I R) (B : Matrix I J R) (E : Matrix J I R)
    (D : Matrix J J R) :
    (pencil P A B E D).det.coeff (Fintype.card J) = P.det * D.det := by
  rw [factor,coeff_X_pow_mul',ite_eq_left le_rfl,tsub_self,coeff_zero_eq_eval_zero]
  change evalRingHom 0 (reduced P A B E D).det = _
  rw [RingHom.map_det]
  have e : (evalRingHom 0).mapMatrix (reduced P A B E D) = fromBlocks P 0 E D := by
    ext i j
    cases i <;> cases j <;> simp [reduced]
  rw [e,det_fromBlocks_zero₁₂]

theorem lower (P A : Matrix I I R) (B : Matrix I J R) (E : Matrix J I R)
    (D : Matrix J J R) (r : ℕ) (h : r < Fintype.card J) :
    (pencil P A B E D).det.coeff r = 0 := by
  rw [factor,coeff_X_pow_mul',ite_eq_right (not_le.mpr h)]

variable {K : Type} [Field K]

lemma nonsingular (D : Matrix J J K) :
    D.det ≠ 0 ↔ Function.Injective D.mulVec := by
  rw [mulVec_injective_iff_isUnit,isUnit_iff_isUnit_det,isUnit_iff_ne_zero]

theorem detect (P A : Matrix I I K) (B : Matrix I J K) (E : Matrix J I K)
    (D : Matrix J J K) (r : ℕ) (floor : r ≤ Fintype.card J) (unit : P.det ≠ 0) :
    Laurent.read (pencil P A B E D).det r ≠ 0 ↔
      Fintype.card J = r ∧ Function.Injective D.mulVec := by
  rw [Laurent.coefficient]
  rcases floor.eq_or_lt with h|h
  · rw [h,leading,← nonsingular]; simp [unit]
  rw [lower P A B E D r h]
  simp [h.ne']

theorem skew_leading {n : ℕ} (P A : Matrix I I K) (B : Matrix I (Fin n) K)
    (E : Matrix (Fin n) I K) (D : Pfaffian.Mat n K) (odd : (2:K) ≠ 0) (sk : Dᵀ = -D) :
    Laurent.read (pencil P A B E D).det n = P.det * Pfaffian.pf n D ^ 2 := by
  rw [Laurent.coefficient,Pfaffian.pf_sq odd _ _ sk]
  simpa using leading P A B E D

/-- Read the outer coefficient over the inner polynomial ring. Off-diagonal
blocks need no vanishing beyond the common outer parameter. -/
def stacked (P : Matrix I I K) (A : Matrix I I K[X]) (B : Matrix I (J ⊕ L) K[X])
    (E : Matrix (J ⊕ L) I K[X]) (Q T : Matrix J J K)
    (U : Matrix J L K) (V : Matrix L J K) (D : Matrix L L K) :=
  pencil (P.map C) A B E (pencil Q T U V D)

theorem iterated (P : Matrix I I K) (A : Matrix I I K[X]) (B : Matrix I (J ⊕ L) K[X])
    (E : Matrix (J ⊕ L) I K[X]) (Q T : Matrix J J K)
    (U : Matrix J L K) (V : Matrix L J K) (D : Matrix L L K) (n : ℕ) :
    ((stacked P A B E Q T U V D).det.coeff (Fintype.card (J ⊕ L))).coeff n =
      P.det * (pencil Q T U V D).det.coeff n := by
  have e : (P.map (C : K →+* K[X])).det = C P.det := (RingHom.map_det (C : K →+* K[X]) P).symm
  rw [stacked,leading,e,coeff_C_mul]

theorem three_layers (P : Matrix I I K) (A : Matrix I I K[X]) (B : Matrix I (J ⊕ L) K[X])
    (E : Matrix (J ⊕ L) I K[X]) (Q T : Matrix J J K)
    (U : Matrix J L K) (V : Matrix L J K) (D : Matrix L L K)
    (s t : ℕ) (hp : P.det ≠ 0) (hq : Q.det ≠ 0)
    (base : 2*t+2*s ≤ Fintype.card (J ⊕ L))
    (second : Fintype.card (J ⊕ L) = 2*t+2*s → 2*s ≤ Fintype.card L) :
    ((stacked P A B E Q T U V D).det.coeff (2*t+2*s)).coeff (2*s) ≠ 0 ↔
      Fintype.card J = 2*t ∧ Fintype.card L = 2*s ∧ Function.Injective D.mulVec := by
  rcases base.eq_or_lt with h|h
  · have f := second h.symm
    rw [h,iterated,← Laurent.coefficient]
    have eq : Fintype.card J = 2*t ↔ Fintype.card L = 2*s := by
      rw [Fintype.card_sum] at h
      omega
    rw [mul_ne_zero_iff,detect _ _ _ _ _ _ f hq,eq]
    simp [hp]
  rw [stacked,lower _ _ _ _ _ _ h,coeff_zero]
  rw [Fintype.card_sum] at h
  simp only [ne_eq,not_true_eq_false,false_iff]
  rintro ⟨a,b,_⟩
  omega

end
end Stack

end HigherAndOddCasselsTate
