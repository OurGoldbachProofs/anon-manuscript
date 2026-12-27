module
public import SymmetricTableauxAndCodingBounds.TabDualLocal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

noncomputable section

namespace SymmetricTableauxAndCodingBounds.Tableau

open Finset

variable {m n : ℕ} {a : Shape}

/-- Chains of vertical strips encode tableaux of the transposed shape. -/
structure Vertical (a : Shape) (m : ℕ) where
  step : ℕ → Shape
  start : step 0 = 0
  grow : ∀ i, Vert (step i) (step (i+1))
  stop : ∀ i, m ≤ i → step i = a

noncomputable def Vertical.content (T : Vertical a m) (i : Fin m) :=
  size (T.step (i.val+1)) - size (T.step i.val)

lemma Vertical.valid (T : Vertical a m) (i : ℕ) : Valid (T.step i) := (T.grow i).1

lemma Vertical.valid_shape (T : Vertical a m) : Valid a := T.stop m le_rfl ▸ T.valid m

lemma Vertical.mono (T : Vertical a m) {i j : ℕ} (h : i ≤ j) (k : ℕ) :
    T.step i k ≤ T.step j k := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact ih.trans ((T.grow j).2.2 k).1

lemma Vertical.le (T : Vertical a m) (i k : ℕ) : T.step i k ≤ a k := by
  have h := T.mono (le_max_left i m) k
  rw [T.stop _ (le_max_right _ _)] at h
  exact h

def Vertical.ofChain (f : ℕ → Shape) (m : ℕ) (hz : f 0 = 0)
    (h : ∀ i, Vert (f i) (f (i+1))) : Vertical (f m) m where
  step i := f (min i m)
  start := by simp [hz]
  grow i := by
    by_cases hi : i < m
    · rw [min_eq_left hi.le, min_eq_left hi]
      exact h i
    · rw [min_eq_right (by omega : m ≤ i), min_eq_right (by omega : m ≤ i+1)]
      exact (h m).1.vert
  stop i hi := by rw [min_eq_right hi]

noncomputable def Vertical.encode (T : Vertical a m) (i : Fin m) (j : Fin (height a)) :
    Fin (size a + 1) :=
  ⟨T.step i j, Nat.lt_succ_of_le ((T.le i j).trans (T.valid_shape.row_le j))⟩

@[ext] theorem Vertical.ext {T U : Vertical a m} (h : ∀ i < m, T.step i = U.step i) : T = U := by
  have he : T.step = U.step := by
    funext i
    rcases lt_or_ge i m with hi|hi
    · exact h i hi
    · rw [T.stop i hi, U.stop i hi]
  cases T; cases U; congr

lemma Vertical.encode_injective (a : Shape) (m : ℕ) :
    Function.Injective (@Vertical.encode m a) := by
  intro T U h
  apply Vertical.ext
  intro i hi
  funext j
  by_cases hj : j < height a
  · exact congrArg Fin.val (congrFun (congrFun h ⟨i,hi⟩) ⟨j,hj⟩)
  · have hz := T.valid_shape.row_zero T.valid_shape.height_zero (le_of_not_gt hj)
    exact (Nat.eq_zero_of_le_zero ((T.le i j).trans_eq hz)).trans
      (Nat.eq_zero_of_le_zero ((U.le i j).trans_eq hz)).symm

noncomputable instance verticalFintype (a : Shape) (m : ℕ) : Fintype (Vertical a m) :=
  Fintype.ofInjective _ (Vertical.encode_injective a m)

abbrev DualPair (m n : ℕ) := Σ a : Shape, SSYT a n × Vertical a m

theorem dual_ext {u v : DualPair m n}
    (h : ∀ j ≤ n, u.2.1.step j = v.2.1.step j)
    (g : ∀ i ≤ m, u.2.2.step i = v.2.2.step i) : u = v := by
  obtain ⟨a, p, q⟩ := u
  obtain ⟨b, x, y⟩ := v
  change ∀ j ≤ n, p.step j = x.step j at h
  change ∀ i ≤ m, q.step i = y.step i at g
  have he := h n le_rfl
  rw [p.stop _ le_rfl, x.stop _ le_rfl] at he
  subst b
  obtain rfl := SSYT.ext (fun j hj => h j hj.le)
  obtain rfl := Vertical.ext (fun i hi => g i hi.le)
  rfl

variable (B : Fin m → Fin n → Fin 2)

def bit (i j : ℕ) : ℕ := pad (fun p q => (B p q).val) i j

lemma bit_le (i j : ℕ) : bit B i j ≤ 1 := by
  unfold bit pad
  split_ifs
  · dsimp only
    omega
  all_goals omega

noncomputable def dualGrid : ℕ → ℕ → Shape
  | 0 => fun _ => 0
  | i+1 => fun j => Nat.rec 0 (fun t left =>
      dualBump (dualGrid i t) (dualGrid i (t+1)) left (bit B i t)) j

@[simp] lemma dualGrid_zero (j : ℕ) : dualGrid B 0 j = 0 := by rw [dualGrid]

@[simp] lemma dualGrid_zero' (i : ℕ) : dualGrid B i 0 = 0 := by cases i <;> rfl

lemma dualGrid_step (i j : ℕ) : dualGrid B (i+1) (j+1) =
    dualBump (dualGrid B i j) (dualGrid B i (j+1)) (dualGrid B (i+1) j) (bit B i j) := rfl

lemma dualGrid_strip (i j : ℕ) : Vert (dualGrid B i j) (dualGrid B (i+1) j) ∧
    Strip (dualGrid B i j) (dualGrid B i (j+1)) := by
  induction i generalizing j with
  | zero =>
    refine ⟨?_, by simp only [dualGrid_zero]; exact valid_zero.strip⟩
    induction j with
    | zero => simpa only [dualGrid_zero'] using valid_zero.vert
    | succ j ih =>
      rw [dualGrid_step]
      exact (dualBump_strips (by simp only [dualGrid_zero]; exact valid_zero.strip)
        ih (bit_le _ _ _)).1
  | succ i ih =>
    induction j with
    | zero =>
      refine ⟨by simp only [dualGrid_zero']; exact valid_zero.vert, ?_⟩
      rw [dualGrid_step]
      exact (dualBump_strips (ih 0).2 (ih 0).1 (bit_le _ _ _)).2
    | succ j hj =>
      refine ⟨?_, ?_⟩
      · rw [dualGrid_step (i := i+1) (j := j)]
        exact (dualBump_strips hj.2 hj.1 (bit_le _ _ _)).1
      · rw [dualGrid_step (i := i) (j := j+1)]
        exact (dualBump_strips (ih (j+1)).2 (ih (j+1)).1 (bit_le _ _ _)).2

theorem dualGrid_size_step (i j : ℕ) :
    size (dualGrid B (i+1) (j+1)) + size (dualGrid B i j) =
      size (dualGrid B i (j+1)) + size (dualGrid B (i+1) j) + bit B i j := by
  rw [dualGrid_step]
  exact dualBump_size (dualGrid_strip B i j).2 (dualGrid_strip B i j).1 (bit_le _ _ _)

theorem dualGrid_row (i j : ℕ) : size (dualGrid B (i+1) j) =
    size (dualGrid B i j) + ∑ p ∈ range j, bit B i p := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ]
    have := dualGrid_size_step B i j
    omega

theorem dualGrid_col (i j : ℕ) : size (dualGrid B i (j+1)) =
    size (dualGrid B i j) + ∑ p ∈ range i, bit B p j := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ]
    have := dualGrid_size_step B i j
    omega

def dualInsert : DualPair m n :=
  ⟨dualGrid B m n,
   SSYT.ofChain (dualGrid B m) n (dualGrid_zero' _ _)
     (fun j => (dualGrid_strip _ m j).2) (dualGrid_strip _ m n).1.1,
   Vertical.ofChain (fun i => dualGrid B i n) m (dualGrid_zero _ _)
     (fun i => (dualGrid_strip _ i n).1)⟩

lemma dualInsert_P {j : ℕ} (h : j ≤ n) : (dualInsert B).2.1.step j = dualGrid B m j := by
  change dualGrid B m (min j n) = _
  rw [min_eq_left h]

lemma dualInsert_Q {i : ℕ} (h : i ≤ m) : (dualInsert B).2.2.step i = dualGrid B i n := by
  change dualGrid B (min i m) n = _
  rw [min_eq_left h]

theorem dualContent_P (j : Fin n) : (dualInsert B).2.1.content j = ∑ i, (B i j).val := by
  rw [SSYT.content, dualInsert_P _ j.isLt, dualInsert_P _ j.isLt.le,
    dualGrid_col, Nat.add_sub_cancel_left, sum_fin_eq_sum_range]
  simp [bit, pad, j.isLt]

theorem dualContent_Q (i : Fin m) : (dualInsert B).2.2.content i = ∑ j, (B i j).val := by
  rw [Vertical.content, dualInsert_Q _ i.isLt, dualInsert_Q _ i.isLt.le,
    dualGrid_row, Nat.add_sub_cancel_left, sum_fin_eq_sum_range]
  simp [bit, pad, i.isLt]

end SymmetricTableauxAndCodingBounds.Tableau
