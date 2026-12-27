module
public import SymmetricTableauxAndCodingBounds.TabStrip

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

noncomputable section

namespace SymmetricTableauxAndCodingBounds.Tableau

open Finset

/-- Zero padding of a finite matrix. -/
def pad {m n : ℕ} (A : Fin m → Fin n → ℕ) (i j : ℕ) : ℕ :=
  if h : i < m then if k : j < n then A ⟨i,h⟩ ⟨j,k⟩ else 0 else 0

/-- Forward row insertion. The shape at (i,j) describes the first i
matrix rows restricted to the first j letters. -/
noncomputable def grid (A : ℕ → ℕ → ℕ) : ℕ → ℕ → Shape
  | 0 => fun _ => 0
  | i+1 => fun j => Nat.rec 0 (fun t left =>
      bump (grid A i t) (grid A i (t+1)) left (A i t)) j

variable (A : ℕ → ℕ → ℕ)

@[simp] lemma grid_zero (j : ℕ) : grid A 0 j = 0 := by rw [grid]

@[simp] lemma grid_zero' (i : ℕ) : grid A i 0 = 0 := by cases i <;> rfl

lemma grid_step (i j : ℕ) : grid A (i+1) (j+1) =
    bump (grid A i j) (grid A i (j+1)) (grid A (i+1) j) (A i j) := rfl

lemma grid_strip (i j : ℕ) : Strip (grid A i j) (grid A (i+1) j) ∧
    Strip (grid A i j) (grid A i (j+1)) := by
  induction i generalizing j with
  | zero =>
    refine ⟨?_, by simp only [grid_zero]; exact valid_zero.strip⟩
    induction j with
    | zero => simpa only [grid_zero'] using valid_zero.strip
    | succ j ih =>
      rw [grid_step]
      exact (bump_strips (by simp only [grid_zero]; exact valid_zero.strip) ih _).1
  | succ i ih =>
    induction j with
    | zero =>
      refine ⟨by simp only [grid_zero']; exact valid_zero.strip, ?_⟩
      rw [grid_step]
      exact (bump_strips (ih 0).2 (ih 0).1 _).2
    | succ j hj =>
      refine ⟨?_, ?_⟩
      · rw [grid_step (i := i+1) (j := j)]
        exact (bump_strips hj.2 hj.1 _).1
      · rw [grid_step (i := i) (j := j+1)]
        exact (bump_strips (ih (j+1)).2 (ih (j+1)).1 _).2

lemma grid_valid (i j : ℕ) : Valid (grid A i j) := by
  induction j with
  | zero => simpa only [grid_zero'] using valid_zero
  | succ j ih => exact (grid_strip A i j).2.valid ih

theorem grid_swap (i j : ℕ) : grid (fun x y => A y x) j i = grid A i j := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    induction j with
    | zero => simp
    | succ j hj =>
      rw [grid_step, grid_step A, ih, ih, hj, bump_symm]

theorem grid_size_step (i j : ℕ) :
    size (grid A (i+1) (j+1)) + size (grid A i j) =
      size (grid A i (j+1)) + size (grid A (i+1) j) + A i j := by
  rw [grid_step]
  exact bump_size (grid_valid A i j) (grid_strip A i j).2 (grid_strip A i j).1 _

theorem grid_row (i n : ℕ) : size (grid A (i+1) n) =
    size (grid A i n) + ∑ j ∈ range n, A i j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have := grid_size_step A i n
    omega

theorem grid_col (m j : ℕ) : size (grid A m (j+1)) =
    size (grid A m j) + ∑ i ∈ range m, A i j := by
  simpa only [grid_swap] using grid_row (fun x y => A y x) j m

/-- A tableau is encoded by its subdiagrams of letters below each
threshold. Interlacing says equal letters never share a column. -/
structure SSYT (a : Shape) (n : ℕ) where
  step : ℕ → Shape
  start : step 0 = 0
  grow : ∀ i, Strip (step i) (step (i+1))
  stop : ∀ i, n ≤ i → step i = a

variable {m n : ℕ} {a : Shape}

noncomputable def SSYT.content (T : SSYT a n) (j : Fin n) :=
  size (T.step (j.val+1)) - size (T.step j.val)

lemma SSYT.valid (T : SSYT a n) (i : ℕ) : Valid (T.step i) := by
  induction i with
  | zero => rw [T.start]; exact valid_zero
  | succ i ih => exact (T.grow i).valid ih

lemma SSYT.valid_shape (T : SSYT a n) : Valid a := T.stop n le_rfl ▸ T.valid n

lemma SSYT.mono (T : SSYT a n) {i j : ℕ} (h : i ≤ j) (k : ℕ) :
    T.step i k ≤ T.step j k := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact ih.trans ((T.grow j k).1)

lemma SSYT.le (T : SSYT a n) (i k : ℕ) : T.step i k ≤ a k := by
  have h := T.mono (le_max_left i n) k
  rw [T.stop _ (le_max_right _ _)] at h
  exact h

theorem SSYT.content_sum (T : SSYT a n) : ∑ j, T.content j = size a := by
  have aux (i : ℕ) :
      ∑ j ∈ range i, (size (T.step (j+1)) - size (T.step j)) = size (T.step i) := by
    induction i with
    | zero => simp [T.start]
    | succ i ih =>
      rw [sum_range_succ, ih, Nat.add_sub_of_le ((T.grow i).size_le (T.valid i))]
  unfold SSYT.content
  rw [Fin.sum_univ_eq_sum_range (fun j => size (T.step (j+1)) - size (T.step j))]
  exact (aux n).trans (congrArg size (T.stop n le_rfl))

def SSYT.ofChain (f : ℕ → Shape) (n : ℕ) (hz : f 0 = 0)
    (h : ∀ i, Strip (f i) (f (i+1))) (hv : Valid (f n)) : SSYT (f n) n where
  step i := f (min i n)
  start := by simp [hz]
  grow i := by
    by_cases hi : i < n
    · rw [min_eq_left hi.le, min_eq_left hi]
      exact h i
    · rw [min_eq_right (by omega : n ≤ i), min_eq_right (by omega : n ≤ i+1)]
      exact hv.strip
  stop i hi := by rw [min_eq_right hi]

abbrev Pair (m n : ℕ) := Σ a : Shape, SSYT a n × SSYT a m

theorem pair_ext {u v : Pair m n}
    (h : ∀ j ≤ n, u.2.1.step j = v.2.1.step j)
    (g : ∀ i ≤ m, u.2.2.step i = v.2.2.step i) : u = v := by
  obtain ⟨a, p, q⟩ := u
  obtain ⟨b, x, y⟩ := v
  change ∀ j ≤ n, p.step j = x.step j at h
  change ∀ i ≤ m, q.step i = y.step i at g
  have he := h n le_rfl
  rw [p.stop _ le_rfl, x.stop _ le_rfl] at he
  subst b
  have ep : p.step = x.step := by
    funext j
    rcases le_total j n with hj | hj
    · exact h j hj
    · rw [p.stop _ hj, x.stop _ hj]
  have eq : q.step = y.step := by
    funext i
    rcases le_total i m with hi | hi
    · exact g i hi
    · rw [q.stop _ hi, y.stop _ hi]
  cases p; cases q; cases x; cases y
  congr

def insert (B : Fin m → Fin n → ℕ) : Pair m n :=
  ⟨grid (pad B) m n,
   SSYT.ofChain (grid (pad B) m) n (grid_zero' _ _) (fun j => (grid_strip _ m j).2)
     (grid_valid _ _ _),
   SSYT.ofChain (fun i => grid (pad B) i n) m (grid_zero _ _) (fun i => (grid_strip _ i n).1)
     (grid_valid _ _ _)⟩

variable (B : Fin m → Fin n → ℕ)

lemma insert_P {j : ℕ} (h : j ≤ n) : (insert B).2.1.step j = grid (pad B) m j := by
  change grid (pad B) m (min j n) = _
  rw [min_eq_left h]

lemma insert_Q {i : ℕ} (h : i ≤ m) : (insert B).2.2.step i = grid (pad B) i n := by
  change grid (pad B) (min i m) n = _
  rw [min_eq_left h]

theorem content_P (j : Fin n) : (insert B).2.1.content j = ∑ i, B i j := by
  rw [SSYT.content, insert_P _ j.isLt, insert_P _ j.isLt.le, grid_col, Nat.add_sub_cancel_left,
    sum_fin_eq_sum_range]
  simp [pad, j.isLt]

theorem content_Q (i : Fin m) : (insert B).2.2.content i = ∑ j, B i j := by
  rw [SSYT.content, insert_Q _ i.isLt, insert_Q _ i.isLt.le, grid_row, Nat.add_sub_cancel_left,
    sum_fin_eq_sum_range]
  simp [pad, i.isLt]

end SymmetricTableauxAndCodingBounds.Tableau
