import Char2Symplectic.Universal.GraphSchur
import Char2Symplectic.Universal.GraphCopy

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Char2Symplectic.Universal.Graph.Data
noncomputable section
variable {K : Type*} [Field K] {k m n : ℕ}

theorem row_mul {l : ℕ} (M : Matrix (Fin l) (Fin m) K) (N : Matrix (Fin m) (Fin n) K)
    (v : Fin n → V K) (i : Fin l) :
    row ((M * N) i) v = row (M i) (fun j => row (N j) v) := by
  simp only [row, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm]

theorem row_sub (A B : Matrix (Fin m) (Fin n) K) (i : Fin m) (v : Fin n → V K) :
    row ((A - B) i) v = row (A i) v - row (B i) v := by
  simp [row, sub_smul, Finset.sum_sub_distrib]

theorem row_one (v : Fin m → V K) (i : Fin m) :
    row ((1 : Matrix (Fin m) (Fin m) K) i) v = v i := by
  simp [row, Matrix.one_apply, ite_smul]

theorem row_diagonal (l : Fin m → K) (v : Fin m → V K) (i : Fin m) :
    row ((Matrix.diagonal l) i) v = l i • v i := by
  simp [row, Matrix.diagonal_apply, ite_smul]

theorem graphShift (s e z : K) :
    A s e z = A 0 e z + s • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A] <;> ring

abbrev Split (k m n : ℕ) := (Fin m ⊕ Fin n) ≃ Fin k

def left (u : Split k m n) (i : Fin m) := u (Sum.inl i)
def right (u : Split k m n) (j : Fin n) := u (Sum.inr j)

theorem split_exists (p : Fin m → Fin k) (hp : Function.Injective p) (hm : 0 < m) :
    ∃ n < k, ∃ u : Split k m n, left u = p := by
  classical
  let T := {x // x ∉ Set.range p}
  let u : Split k m (Fintype.card T) :=
    ((Equiv.ofInjective p hp).sumCongr (Fintype.equivFin T).symm).trans
      (Equiv.sumCompl (fun x => x ∈ Set.range p))
  have h := Fintype.card_congr u
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at h
  exact ⟨_, by omega, u, rfl⟩

theorem split_row (u : Split k m n) (l : Fin k → K) (v : Fin k → V K) :
    row l v = row (l ∘ left u) (v ∘ left u) + row (l ∘ right u) (v ∘ right u) := by
  unfold row
  rw [← u.sum_comp (fun i => l i • v i), Fintype.sum_sum_type]
  rfl

variable (D : Data K k)
variable (u : Split k m n)

def pivot := D.W.submatrix (left u) (left u)
def cross := D.W.submatrix (left u) (right u)
def remain := D.W.submatrix (right u) (right u)

theorem split_left (v : Fin k → V K) (i : Fin m) :
    row (D.W (left u i)) v =
      row (D.pivot u i) (v ∘ left u) + row (D.cross u i) (v ∘ right u) :=
  split_row u _ _

variable [CharP K 2]

/-- Move every scalar shift into the corresponding diagonal entry. -/
def normalizedData : Data K k where
  e := D.e
  s := 0
  W := D.W - Matrix.diagonal D.s
  C := D.C
  line := D.line
  symp := D.symp
  reciprocity i j := by
    have h := D.reciprocity i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.sub_apply]
      grind
    · simp [hij, Ne.symm hij] at h ⊢
      exact h

theorem normalized_good {z : Fin k → K} (h : D.normalizedData.Good z) : D.Good z := by
  intro v ha hv
  refine h v ha fun i => ?_
  change D.C i (row ((D.W - Matrix.diagonal D.s) i) v) =
    (A 0 (D.e i) (z i)).mulVec (D.C i (v i))
  rw [row_sub, row_diagonal, map_sub, map_smul, show D.C i (row (D.W i) v) = _ from hv i,
    graphShift, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, add_sub_cancel_right]

theorem zero_symmetric {i : Fin k} (hi : D.e i = 0) (j : Fin k) :
    D.W i j = D.W j i := by
  apply CharTwo.add_eq_zero.mp
  rw [D.reciprocity, hi]
  simp

theorem pivot_symm (he : ∀ i, D.e (left u i) = 0) :
    (D.pivot u).transpose = D.pivot u := by
  ext i j
  exact D.zero_symmetric (he j) _

def reduced (he : ∀ i, D.e (left u i) = 0) : Data K n where
  e := D.e ∘ right u
  s := D.s ∘ right u
  W := D.remain u - (D.cross u).transpose * (D.pivot u)⁻¹ * D.cross u
  C := D.C ∘ right u
  line := D.line
  symp i := D.symp (right u i)
  reciprocity i j := by
    have h := congrArg (fun A => A i j)
      (schurReciprocity (D.remain u) (D.cross u) (D.pivot u) (D.pivot_symm u he))
    simp only [Matrix.add_apply, Matrix.transpose_apply] at h
    rw [h]
    change D.W (right u i) (right u j) + D.W (right u j) (right u i) = _
    rw [D.reciprocity]
    simp [right]

theorem split_right (he : ∀ i, D.e (left u i) = 0) (v : Fin k → V K) (i : Fin n) :
    row (D.W (right u i)) v =
      row ((D.cross u).transpose i) (v ∘ left u) + row (D.remain u i) (v ∘ right u) := by
  rw [split_row u]
  have hs : D.W (right u i) ∘ left u = (D.cross u).transpose i := by
    funext j
    exact (D.zero_symmetric (he j) _).symm
  rw [hs]
  rfl

theorem pivot_solve (hdet : IsUnit (D.pivot u).det) (v : Fin k → V K)
    (hv : ∀ i, row (D.W (left u i)) v = 0) :
    v ∘ left u = fun i => row (((D.pivot u)⁻¹ * D.cross u) i) (v ∘ right u) := by
  have hrow : (fun i => row (D.pivot u i) (v ∘ left u)) =
      (fun i => row (D.cross u i) (v ∘ right u)) := by
    funext i
    have h := hv i
    rw [D.split_left] at h
    ext j
    exact CharTwo.add_eq_zero.mp (congrFun h j)
  funext i
  rw [row_mul, ← hrow, ← row_mul, Matrix.nonsing_inv_mul _ hdet, row_one]

theorem reduced_row (he : ∀ i, D.e (left u i) = 0) (hdet : IsUnit (D.pivot u).det)
    (v : Fin k → V K) (hv : ∀ i, row (D.W (left u i)) v = 0) (i : Fin n) :
    row ((D.reduced u he).W i) (v ∘ right u) = row (D.W (right u i)) v := by
  change row ((D.remain u - (D.cross u).transpose * (D.pivot u)⁻¹ * D.cross u) i) _ = _
  rw [D.split_right u he, D.pivot_solve u hdet v hv, Matrix.mul_assoc, row_sub, row_mul]
  ext j
  simp only [Pi.sub_apply, Pi.add_apply, sub_eq_add_neg, CharTwo.neg_eq, add_comm]

def extendZero (z : Fin n → K) : Fin k → K :=
  fun i => Sum.elim (fun _ => 0) z (u.symm i)

/-- Fill the selected places by the zero parameter and lift the zero-kernel
property, using the exact solutions of the pivot equations. -/
theorem lift_reduced (he : ∀ i, D.e (left u i) = 0) (hdet : IsUnit (D.pivot u).det)
    (hs : ∀ i, D.e i = 0 → D.s i = 0) {z : Fin n → K} (hz : (D.reduced u he).Good z) :
    D.Good (extendZero u z) := by
  intro v ha hv
  have hl (i : Fin m) : row (D.W (left u i)) v = 0 := by
    apply (D.C (left u i)).injective
    have ht : extendZero u z (left u i) = 0 := by simp [extendZero, left]
    rw [map_zero, show D.C (left u i) (row (D.W (left u i)) v) = _ from hv (left u i),
      ht, hs _ (he i), he]
    ext j
    fin_cases j <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hr : v ∘ right u = 0 := by
    apply hz
    · obtain ⟨a, ha⟩ := ha
      rw [split_row u] at ha
      have h0 : row (D.e ∘ left u) (v ∘ left u) = 0 := by
        simp [row, he]
      rw [h0, zero_add] at ha
      exact ⟨a, ha⟩
    · intro i
      unfold Satisfies
      rw [D.reduced_row u he hdet v hl]
      have ht : extendZero u z (right u i) = z i := by simp [extendZero, right]
      have h := hv (right u i)
      rw [ht] at h
      exact h
  have hl0 := D.pivot_solve u hdet v hl
  rw [hr] at hl0
  simp [row] at hl0
  funext i
  obtain ⟨a | b, rfl⟩ := u.surjective i
  · exact congrFun hl0 a
  · exact congrFun hr b

/-- A nonzero symmetric principal part has a nonsingular principal pivot
of order one or two. -/
theorem find_pivot (hw : ¬∀ i l, D.e i = 0 → D.e l = 0 → D.W i l = 0) :
    ∃ m, 0 < m ∧ ∃ p : Fin m → Fin k, Function.Injective p ∧
      (∀ i, D.e (p i) = 0) ∧ IsUnit (D.W.submatrix p p).det := by
  by_cases hd : ∀ i, D.e i = 0 → D.W i i = 0
  · push Not at hw
    obtain ⟨i, j, hi, hj, hn⟩ := hw
    have hij : i ≠ j := by
      intro h
      subst j
      exact hn (hd i hi)
    refine ⟨2, by decide, ![i, j], ?_, ?_, ?_⟩
    · intro a b
      fin_cases a <;> fin_cases b <;> simp [hij, Ne.symm hij]
    · intro a
      fin_cases a
      · exact hi
      · exact hj
    · rw [Matrix.det_fin_two]
      change IsUnit (D.W i i * D.W j j - D.W i j * D.W j i)
      rw [hd i hi, zero_mul, zero_sub, D.zero_symmetric hj]
      exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr (mul_ne_zero hn hn))
  · push Not at hd
    obtain ⟨i, hi, hn⟩ := hd
    refine ⟨1, by decide, fun _ => i, ?_, fun _ => hi, ?_⟩
    · exact fun _ _ _ => Subsingleton.elim _ _
    · rw [Matrix.det_fin_one]
      exact isUnit_iff_ne_zero.mpr hn

/-- Reduce every input to a system with the residual zero block of (6).
The hypothesis for smaller sizes is used after each one- or two-place pivot. -/
theorem reduce
    (h : ∀ j ≤ k, ∀ B : Data K j, (∀ i, B.e i = 0 → B.s i = 0) →
      (∀ i l, B.e i = 0 → B.e l = 0 → B.W i l = 0) → ∃ z, B.Good z) :
    ∃ z, D.Good z := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    let A := D.normalizedData
    have hs : ∀ i, A.e i = 0 → A.s i = 0 := fun _ _ => rfl
    suffices hex : ∃ z, A.Good z by
      obtain ⟨z, hz⟩ := hex
      exact ⟨z, D.normalized_good hz⟩
    by_cases hw : ∀ i l, A.e i = 0 → A.e l = 0 → A.W i l = 0
    · exact h k le_rfl A hs hw
    obtain ⟨m, hm, p, hp, he, hd⟩ := A.find_pivot hw
    obtain ⟨n, hn, u, hu⟩ := split_exists p hp hm
    subst p
    obtain ⟨z, hz⟩ := ih n hn (A.reduced u he) (fun j hj => h j (hj.trans hn.le))
    exact ⟨_, A.lift_reduced u he hd hs hz⟩

#print axioms normalized_good
#print axioms pivot_solve
#print axioms reduced_row
#print axioms lift_reduced
#print axioms find_pivot
#print axioms reduce

end
#print axioms row_mul
#print axioms row_sub
#print axioms row_one
#print axioms row_diagonal
#print axioms graphShift
#print axioms split_exists
#print axioms split_row
#print axioms split_left
#print axioms zero_symmetric
#print axioms pivot_symm
#print axioms split_right

end Char2Symplectic.Universal.Graph.Data
