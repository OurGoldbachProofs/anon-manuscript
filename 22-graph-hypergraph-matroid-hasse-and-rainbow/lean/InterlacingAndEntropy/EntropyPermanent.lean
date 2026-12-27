module
public import InterlacingAndEntropy.EntropyOrder

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace InterlacingAndEntropy.Entropy
open Finset Real
open scoped Classical

open Equiv
variable {I : Type} [Fintype I] [DecidableEq I] (A : I → Finset I)

def matchings : Finset (Perm I) := univ.filter fun σ => ∀ i, σ i ∈ A i

theorem allowed (w : matchings A) (i : I) : w.val i ∈ A i :=
  (mem_filter.mp w.prop).2 i

def earlier (p : Perm I) (i : I) := univ.filter fun j => rankOf p j < rankOf p i

def row (w : matchings A) : I → I := w.val

def history (p : Perm I) (i : I) := proj (earlier p i) (row A)

def choices (p : Perm I) (i : I) (x : earlier p i → I) :=
  (A i).filter fun c => ∀ j, x j ≠ c

theorem permitted (p : Perm I) (i : I) (w : matchings A) :
    w.val i ∈ choices A p i (history A p i w) := by
  refine mem_filter.mpr ⟨allowed A w i, fun j he => ?_⟩
  have h : j.val = i := w.val.injective he
  exact (mem_filter.mp j.prop).2.ne (congrArg (rankOf p) h)

theorem choice_cost (p : Perm I) (i : I) (w : matchings A) :
    log #(choices A p i (history A p i w)) = cost ((A i).image w.val.symm) p i := by
  unfold cost
  congr 2
  apply card_bij' (fun c _ => w.val.symm c) (fun j _ => w.val j)
  · intro c hc
    obtain ⟨h, h'⟩ := mem_filter.mp hc
    refine mem_filter.mpr ⟨mem_image_of_mem _ h, le_of_not_gt fun hlt => ?_⟩
    exact h' ⟨w.val.symm c, mem_filter.mpr ⟨mem_univ _, hlt⟩⟩ (w.val.apply_symm_apply c)
  · intro j hj
    obtain ⟨h, h'⟩ := mem_filter.mp hj
    obtain ⟨c, hc, rfl⟩ := mem_image.mp h
    refine mem_filter.mpr ⟨by simpa using hc, fun t he => ?_⟩
    have ht : t.val = w.val.symm c := w.val.injective he
    exact h'.not_gt (ht ▸ (mem_filter.mp t.prop).2)
  · exact fun c _ => w.val.apply_symm_apply c
  · exact fun j _ => w.val.symm_apply_apply j

theorem choice_average (i : I) (w : matchings A) :
    ∑ p : Perm I, log #(choices A p i (history A p i w)) =
    Fintype.card (Perm I) * rowLog #(A i) := by
  have hi : i ∈ (A i).image w.val.symm :=
    mem_image.mpr ⟨w.val i, allowed A w i, w.val.symm_apply_apply i⟩
  simp_rw [choice_cost]
  rw [cost_average _ hi, card_image_of_injective _ w.val.symm.injective]

variable (P : Law (matchings A))

def contribution (p : Perm I) (i : I) :=
  cond P (fun w => w.val i) (history A p i)

def budget (p : Perm I) (i : I) :=
  ∑ w, P.prob w * log #(choices A p i (history A p i w))

theorem contribution_le (p : Perm I) (i : I) :
    contribution A P p i ≤ budget A P p i :=
  cond_support P _ _ _ (permitted A p i)

theorem contribution_sum (p : Perm I) :
    ∑ i, contribution A P p i = H P (row A) := by
  rw [← H_full, ordered P (row A) (rankOf p) (rankOf p).injective]
  rfl

theorem budget_sum (i : I) :
    ∑ p : Perm I, budget A P p i = Fintype.card (Perm I) * rowLog #(A i) := by
  unfold budget
  rw [sum_comm]
  simp only [← mul_sum, choice_average, ← sum_mul, P.total, one_mul]

theorem matching_entropy :
    H P (row A) ≤ ∑ i, rowLog #(A i) ∧
    (H P (row A) = ∑ i, rowLog #(A i) ↔ ∀ p i, contribution A P p i = budget A P p i) := by
  have h1 : ∑ p, ∑ i, contribution A P p i = Fintype.card (Perm I) * H P (row A) := by
    simp [contribution_sum]
  have h2 : ∑ p, ∑ i, budget A P p i = Fintype.card (Perm I) * ∑ i, rowLog #(A i) := by
    rw [sum_comm]
    simp only [budget_sum, mul_sum]
  have hp : 0 < (Fintype.card (Perm I) : ℝ) := by positivity
  have hle := fun (p : Perm I) (_ : p ∈ univ) => sum_le_sum
    (s := univ) fun i _ => contribution_le A P p i
  have h := sum_le_sum hle
  rw [h1, h2] at h
  refine ⟨le_of_mul_le_mul_left h hp, ?_⟩
  rw [← mul_right_inj' hp.ne', ← h1, ← h2, sum_eq_sum_iff_of_le hle]
  simp only [mem_univ, forall_const]
  exact forall_congr' fun p => by
    rw [sum_eq_sum_iff_of_le (fun i _ => contribution_le A P p i)]
    simp

def bound := ∏ i, (Nat.factorial #(A i) : ℝ) ^ (1 / (#(A i) : ℝ))

omit [DecidableEq I] in
theorem bound_pos : 0 < bound A :=
  prod_pos fun _ _ => rpow_pos_of_pos (by positivity) _

omit [DecidableEq I] in
theorem log_bound : log (bound A) = ∑ i, rowLog #(A i) := by
  rw [bound, log_prod (fun i _ => (rpow_pos_of_pos (by positivity) _).ne')]
  exact sum_congr rfl fun i _ => by
    rw [log_rpow (by positivity), rowLog]
    ring

theorem log_count [Nonempty (matchings A)] :
    H (uniform (matchings A)) (row A) = log #(matchings A) := by
  rw [H_uniform (X := row A) (fun _ _ h => Subtype.ext (Equiv.ext (congrFun h))), Fintype.card_coe]

theorem bregman : (#(matchings A) : ℝ) ≤ bound A := by
  by_cases hs : (matchings A).Nonempty
  · have : Nonempty (matchings A) := hs.to_subtype
    rw [← log_le_log_iff (by exact_mod_cast card_pos.mpr hs) (bound_pos A), log_bound, ← log_count]
    exact (matching_entropy A _).1
  · rw [not_nonempty_iff_eq_empty.mp hs, card_empty, Nat.cast_zero]
    exact (bound_pos A).le

theorem zero_row (i : I) (h : A i = ∅) : #(matchings A) = 0 := by
  by_contra! he
  obtain ⟨w, hw⟩ := card_pos.mp (Nat.pos_of_ne_zero he)
  have h' := allowed A ⟨w, hw⟩ i
  simp [h] at h'

def rows (M : Matrix I I ℝ) (i : I) := univ.filter fun j => M i j = 1

theorem permanent_count (M : Matrix I I ℝ) (h : ∀ i j, M i j = 0 ∨ M i j = 1) :
    M.permanent = #(matchings (rows M)) := by
  rw [← M.permanent_transpose, Matrix.permanent, matchings, ← sum_boole]
  apply sum_congr rfl
  intro σ _
  simp only [rows, mem_filter, mem_univ, true_and, Matrix.transpose_apply]
  split
  · exact prod_eq_one fun i _ => ‹∀ i, M i (σ i) = 1› i
  · rename_i hn
    obtain ⟨i, hi⟩ := not_forall.mp hn
    exact prod_eq_zero (mem_univ i) ((h i (σ i)).resolve_right hi)

theorem bregman_minc (M : Matrix I I ℝ) (h : ∀ i j, M i j = 0 ∨ M i j = 1) :
    M.permanent ≤ ∏ i, (Nat.factorial #(rows M i) : ℝ) ^ (1 / (#(rows M i) : ℝ)) :=
  (permanent_count M h).trans_le (bregman _)

end InterlacingAndEntropy.Entropy
