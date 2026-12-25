import Char2Transfer.Transfer.AllGraphs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace NumberFieldTwoTorsion
open Universal.Graph
open Transfer.Restricted

abbrev Bit := ZMod 2
abbrev Mat (a b : ℕ) := Matrix (Fin a) (Fin b) Bit
abbrev Columns (a : ℕ) := Fin a → V Bit

variable {b k m : ℕ}

/-- Two copies of scalar localization, in a fixed basis of square classes. -/
def loc (P : Mat b k) : Columns k →ₗ[Bit] Columns b where
  toFun v i := row (P i) v
  map_add' v w := by
    funext i
    simpa using row_linear (P i) v w 1 1
  map_smul' t v := funext fun i => Data.row_smul (P i) v t

theorem loc_apply (P : Mat b k) (v : Columns k) (i : Fin b) :
    loc P v i = row (P i) v := rfl

theorem loc_add (P Q : Mat b k) (v : Columns k) :
    loc (P + Q) v = loc P v + loc Q v := by
  funext i
  simp [loc_apply, row, add_smul, Finset.sum_add_distrib]

theorem loc_mul (P : Mat b m) (Q : Mat m k) (v : Columns k) :
    loc (P * Q) v = loc P (loc Q v) := by
  funext i
  simp only [loc_apply, row, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm]

/-- H is the Hilbert matrix on the scalar boundary. -/
def cross (H : Mat b b) (x y : Columns b) : Bit :=
  ∑ a, ∑ d, H a d * pair (x a) (y d)

def gram (H : Mat b b) (P : Mat b k) (i j : Fin k) : Bit :=
  ∑ a, ∑ d, H a d * P a i * P d j

theorem pullback (H : Mat b b) (P : Mat b k) (v w : Columns k) :
    cross H (loc P v) (loc P w) =
      ∑ i, ∑ j, gram H P i j * pair (v i) (w j) := by
  simp only [cross, loc_apply, pair_row_left]
  simp only [pair_row_right, Finset.mul_sum, gram, Finset.sum_mul]
  calc
    _ = ∑ a, ∑ i, ∑ d, ∑ j, H a d * (P a i * (P d j * pair (v i) (w j))) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm (f := fun j a => ∑ d, H a d * P a i * P d j * pair (v i) (w j))]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      simp only [mul_assoc]

variable (W : Mat k k) (e s : Fin k → Bit)
    (C : Fin k → V Bit ≃ₗ[Bit] V Bit) (H : Mat b b) (P : Mat b k)

/-- Entrywise reciprocity includes the odd self-symbols. -/
def Reciprocal (W : Mat k k) (e : Fin k → Bit) (H : Mat b b) (P : Mat b k) : Prop :=
  ∀ i j, W i j + W j i = gram H P i j + if i = j then e i else 0

theorem reciprocity_sum
    (hc : ∀ i a d, pair (C i a) (C i d) = pair a d)
    (hr : Reciprocal W e H P) (v w : Columns k) :
    ∑ i, pairing W e C v w i = cross H (loc P v) (loc P w) := by
  unfold Reciprocal at hr
  rw [pullback]
  simp only [pairing, hc, pair_row_left, pair_row_right, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => W i j * pair (v j) (w i)),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  simp_rw [← add_mul, hr, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib]
  simp [CharTwo.add_cancel_right]

def Isotropic (H : Mat b b) (T : Submodule Bit (Columns b)) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, cross H x y = 0

/-- Pull a virtual boundary back to the odd valuations before choosing endpoints. -/
theorem select
    (hc : ∀ i a d, pair (C i a) (C i d) = pair a d)
    (hr : Reciprocal W e H P) (T : Submodule Bit (Columns b)) (ht : Isotropic H T) :
    ∃ z : Fin k → Bit, ∀ v : Columns k, loc P v ∈ T →
      (∀ i, C i (loc W v i) = (A (s i) (e i) (z i)).mulVec (C i (v i))) → v = 0 := by
  let D : System Bit k := {
    W := W, e := e, s := s, C := C
    L := T.comap (loc P)
    iso := by
      intro v hv w hw
      rw [reciprocity_sum W e C H P hc hr]
      exact ht _ hv _ hw
  }
  exact universalBinary D hc

/-- S expresses the forced unit coefficients on a scalar complement.
The argument uses the corrected directed matrix, including its diagonal. -/
theorem selectWithUnits
    (F : Mat k m) (U : Mat b m) (S : Mat m k)
    (hc : ∀ i a d, pair (C i a) (C i d) = pair a d)
    (hr : Reciprocal (W + F * S) e H (P + U * S))
    (T : Submodule Bit (Columns b)) (ht : Isotropic H T)
    (hs : ∀ v c, loc P v + loc U c ∈ T → c = loc S v) :
    ∃ z : Fin k → Bit, ∀ (v : Columns k) (c : Columns m), loc P v + loc U c ∈ T →
      (∀ i, C i (loc W v i + loc F c i) = (A (s i) (e i) (z i)).mulVec (C i (v i))) →
      v = 0 ∧ c = 0 := by
  obtain ⟨z,hz⟩ := select (W + F * S) e s C H (P + U * S) hc hr T ht
  refine ⟨z, fun v c h hgraph => ?_⟩
  obtain rfl := hs v c h
  have hv : v = 0 := hz v (by rw [loc_add, loc_mul]; exact h) (by
    intro i
    rw [loc_add, loc_mul]
    exact hgraph i)
  exact ⟨hv, by rw [hv, map_zero]⟩

end NumberFieldTwoTorsion
