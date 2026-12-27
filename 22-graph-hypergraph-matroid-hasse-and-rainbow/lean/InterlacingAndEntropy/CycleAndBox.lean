module
public import InterlacingAndEntropy.TreeDensities

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace InterlacingAndEntropy.Density

open Finset
variable {U V : Type} [Fintype U] [Fintype V]

theorem exchange (g : U → V → ℝ) :
    mean (fun i => mean (g i)) = mean (fun j => mean (fun i => g i j)) := by
  unfold mean
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [sum_comm, mul_right_comm]

theorem tensor_mean (s : ℕ) (g : U → ℝ) :
    mean (fun x : Fin s → U => ∏ i, g (x i)) = mean g ^ s := by
  have h := Fintype.prod_sum (κ := fun _ : Fin s => U) (fun _ i => g i)
  simp [mean, ← h, div_pow]

def biclique (W : U → V → ℝ) (s t : ℕ) :=
  mean fun x : Fin s → U => mean fun y : Fin t → V => ∏ j, ∏ i, W (x i) (y j)

noncomputable def path : ℕ → Tree
  | 0 => .point
  | k+1 => .branch (path k)

theorem path_edges (k : ℕ) : edges (path k) = k := by
  induction k <;> simp_all [path, edges]

open scoped Classical in
noncomputable def walk (A : V → V → ℝ) : ℕ → V → V → ℝ
  | 0 => fun i j => if i = j then 1 else 0
  | k+1 => fun i j => ∑ z, A i z * walk A k z j

theorem walk_sum (A : V → V → ℝ) (k : ℕ) (i : V) :
    (∑ j, walk A k i j) = rooted A (path k) i := by
  classical
  induction k generalizing i with
  | zero => simp [walk, rooted, path]
  | succ k ih =>
    simp only [walk, path, rooted, step]
    rw [sum_comm]
    simp_rw [← mul_sum, ih]

def normKernel (W : V → V → ℝ) (i j : V) := W i j / Fintype.card V

def evenCycle (W : V → V → ℝ) (k : ℕ) :=
  mean fun i => mean fun j => ((Fintype.card V : ℝ) * walk (normKernel W) k i j) ^ 2

variable [Nonempty V]

theorem mean_pow (f : V → ℝ) (hf : ∀ i, 0 ≤ f i) (n : ℕ) :
    mean f ^ n ≤ mean (fun i => f i ^ n) := by
  have h := (convexOn_pow (𝕜 := ℝ) n).map_sum_le (t := univ)
    (w := fun _ : V => 1 / (Fintype.card V : ℝ)) (p := f)
    (fun _ _ => by positivity) (by simp) (fun i _ => hf i)
  simpa [smul_eq_mul, ← mul_sum, mean, div_eq_inv_mul] using h

theorem complete_bipartite [Nonempty U] (W : U → V → ℝ) (hw : ∀ i j, 0 ≤ W i j)
    (s t : ℕ) : mean (fun i => mean (W i)) ^ (s * t) ≤ biclique W s t := by
  let g (x : Fin s → U) (j : V) := ∏ i, W (x i) j
  have hg (x : Fin s → U) (j : V) : 0 ≤ g x j := prod_nonneg fun _ _ => hw _ _
  have h0 (x : Fin s → U) : 0 ≤ mean (g x) :=
    div_nonneg (sum_nonneg fun j _ => hg x j) (by positivity)
  have hh : mean (fun i => mean (W i)) ^ s ≤ mean (fun x => mean (g x)) := by
    rw [exchange W, exchange g]
    refine (mean_pow (fun j => mean (fun i => W i j))
      (fun j => div_nonneg (sum_nonneg fun i _ => hw i j) (by positivity)) s).trans_eq ?_
    exact congrArg mean (funext fun j => (tensor_mean s (fun i => W i j)).symm)
  have hm : 0 ≤ mean (fun i => mean (W i)) :=
    div_nonneg (sum_nonneg fun i _ =>
      div_nonneg (sum_nonneg fun j _ => hw i j) (by positivity)) (by positivity)
  rw [pow_mul]
  refine (pow_le_pow_left₀ (pow_nonneg hm _) hh t).trans ((mean_pow _ h0 t).trans_eq ?_)
  unfold biclique
  exact congrArg mean (funext fun x => (tensor_mean t (g x)).symm)

theorem trees (W : V → V → ℝ) (hw : ∀ i j, 0 ≤ W i j)
    (hs : ∀ i j, W i j = W j i) (t : Tree) :
    mean (fun i => mean (W i)) ^ edges t ≤ mean (rooted (normKernel W) t) := by
  have h := tree (A := normKernel W) (fun i j => div_nonneg (hw i j) (by positivity))
    (fun i j => by unfold normKernel; rw [hs i j]) t
  have e : row (normKernel W) = fun i => mean (W i) := by
    ext i
    simp [row, normKernel, mean, div_eq_mul_inv, sum_mul]
  rwa [e] at h

theorem paths (W : V → V → ℝ) (hw : ∀ i j, 0 ≤ W i j)
    (hs : ∀ i j, W i j = W j i) (k : ℕ) :
    mean (fun i => mean (W i)) ^ k ≤ mean (rooted (normKernel W) (path k)) := by
  simpa only [path_edges] using trees W hw hs (path k)

theorem cycles (W : V → V → ℝ) (hw : ∀ i j, 0 ≤ W i j)
    (hs : ∀ i j, W i j = W j i) (k : ℕ) :
    mean (fun i => mean (W i)) ^ (2 * k) ≤ evenCycle W k := by
  let f (i j : V) := (Fintype.card V : ℝ) * walk (normKernel W) k i j
  have hp (m : ℕ) (i j : V) : 0 ≤ walk (normKernel W) m i j := by
    induction m generalizing i with
    | zero => unfold walk; split <;> simp
    | succ m ih =>
      rw [walk]
      exact sum_nonneg fun z _ => mul_nonneg (div_nonneg (hw _ _) (by positivity)) (ih z)
  have hf (i j : V) : 0 ≤ f i j := mul_nonneg (by positivity) (hp _ i j)
  have hm (i : V) : 0 ≤ mean (f i) :=
    div_nonneg (sum_nonneg fun j _ => hf i j) (by positivity)
  have he (i : V) : mean (f i) = rooted (normKernel W) (path k) i := by
    unfold mean f
    rw [← mul_sum, mul_div_cancel_left₀ _ (by positivity), walk_sum]
  have hn : 0 ≤ mean (fun i => mean (W i)) :=
    div_nonneg (sum_nonneg fun i _ =>
      div_nonneg (sum_nonneg fun j _ => hw i j) (by positivity)) (by positivity)
  rw [mul_comm, pow_mul]
  refine (pow_le_pow_left₀ (pow_nonneg hn k) (paths W hw hs k) 2).trans ?_
  rw [← show (fun i => mean (f i)) = rooted (normKernel W) (path k) from funext he]
  refine (mean_pow _ hm 2).trans ?_
  exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => mean_pow _ (hf i) 2) (by positivity)

end InterlacingAndEntropy.Density
