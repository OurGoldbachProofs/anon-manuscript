import CondensedAnalytic.OperatorIdeals.C4CollRepair
import CondensedAnalytic.OperatorIdeals.C3Assemble

/-! Four exceptional strata and the resulting identity estimate. -/
noncomputable section
open Finset CondensedAnalytic.OperatorIdeals.C3
open scoped Classical
namespace CondensedAnalytic.OperatorIdeals.Further
variable {ι : Type} [DecidableEq ι] {p L : ℕ} {a b : ℝ}

def shell (S : ℕ → ι → Finset ι) (M : ι → ι → ℝ) (j : ℕ) (i h : ι) :=
  if i ≠ h ∧ (j = 0 ∨ i ∈ S j h) ∧ (∀ t, j < t → t ≤ 4 → i ∉ S t h) then M i h else 0

theorem shell_sum (S : ℕ → ι → Finset ι) (M : ι → ι → ℝ) (hm : ∀ i, M i i = 1) :
    M = eye + shell S M 0 + shell S M 1 + shell S M 2 + shell S M 3 + shell S M 4 := by
  funext i h
  by_cases hi : i = h
  · subst h
    simp [eye,shell,hm]
  have h0 : (∀ t, 0 < t → t ≤ 4 → i ∉ S t h) ↔
      i ∉ S 1 h ∧ i ∉ S 2 h ∧ i ∉ S 3 h ∧ i ∉ S 4 h := by
    constructor
    · exact fun h => ⟨h 1 (by decide) (by decide),h 2 (by decide) (by decide),
        h 3 (by decide) (by decide),h 4 (by decide) (by decide)⟩
    rintro ⟨h1,h2,h3,h4⟩ t ht ht'
    interval_cases t <;> assumption
  have h1 : (∀ t, 1 < t → t ≤ 4 → i ∉ S t h) ↔
      i ∉ S 2 h ∧ i ∉ S 3 h ∧ i ∉ S 4 h := by
    constructor
    · exact fun h => ⟨h 2 (by decide) (by decide),h 3 (by decide) (by decide),
        h 4 (by decide) (by decide)⟩
    rintro ⟨h2,h3,h4⟩ t ht ht'
    interval_cases t <;> assumption
  have h2 : (∀ t, 2 < t → t ≤ 4 → i ∉ S t h) ↔ i ∉ S 3 h ∧ i ∉ S 4 h := by
    constructor
    · exact fun h => ⟨h 3 (by decide) (by decide),h 4 (by decide) (by decide)⟩
    rintro ⟨h3,h4⟩ t ht ht'
    interval_cases t <;> assumption
  have h3 : (∀ t, 3 < t → t ≤ 4 → i ∉ S t h) ↔ i ∉ S 4 h := by
    constructor
    · exact fun h => h 4 (by decide) (by decide)
    intro h4 t ht ht'
    interval_cases t
    exact h4
  have h4 : ∀ t, 4 < t → t ≤ 4 → i ∉ S t h := fun _ h h' => (h.not_ge h').elim
  simp only [Pi.add_apply,eye,shell,h0,h1,h2,h3,iff_true_intro h4]
  by_cases e4 : i ∈ S 4 h <;> by_cases e3 : i ∈ S 3 h <;> by_cases e2 : i ∈ S 2 h <;>
    by_cases e1 : i ∈ S 1 h <;> simp [hi,e4,e3,e2,e1]

theorem main_cost [Fintype ι] (hp : 3 ≤ p) (hn : Fintype.card ι = p^18)
    (hl : p^36 * 3^64 < 2^L) (S : ℕ → ι → Finset ι)
    (hs : ∀ j, 1 ≤ j → j ≤ 4 → ∀ h, (S j h).card ≤ 64*p^(18-3*j))
    (M D : ι → ι → ℝ) (hm : HalfCost M a) (hd : HalfCost D b) (hi : ∀ i, (M+D) i i = 1)
    (he : ∀ i h, i ≠ h → ∀ j, j ≤ 4 → (j = 4 ∨ i ∉ S (j+1) h) →
      |(M+D) i h| ≤ 54*(p:ℝ)^j/(p:ℝ)^7) :
    HalfCost (eye (ι := ι)) (7*(a+b+(270+432*(L:ℝ))*(p:ℝ)^29)) := by
  let E := shell S (M+D)
  have hP : 0 < (p:ℝ) := by exact_mod_cast (by omega : 0 < p)
  have he' (j : ℕ) (hj : j ≤ 4) (i h : ι) : |E j i h| ≤ 54*(p:ℝ)^j/(p:ℝ)^7 := by
    unfold E shell
    split
    · rename_i hk
      exact he i h hk.1 j hj (or_iff_not_imp_left.mpr fun hne =>
        hk.2.2 (j+1) (by omega) (by omega))
    rw [abs_zero]
    positivity
  have hrepair (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 4) :=
    repair hp hj hj' hn hl (S j) (hs j hj hj') (E j) (fun i h hh => by
      simp [E,shell,hh,show j ≠ 0 by omega]) (he' j hj')
  obtain ⟨A,ha,ha'⟩ := hrepair 1 (by decide) (by decide)
  obtain ⟨B,hb,hb'⟩ := hrepair 2 (by decide) (by decide)
  obtain ⟨C,hc,hc'⟩ := hrepair 3 (by decide) (by decide)
  obtain ⟨F,hf,hf'⟩ := hrepair 4 (by decide) (by decide)
  let R := -E 0 + (A-E 1) + (B-E 2) + (C-E 3) + (F-E 4)
  have hr (i h) : |R i h| ≤ 54*(1+4*(L:ℝ))/(p:ℝ)^7 := by
    simp only [R,Pi.add_apply,Pi.neg_apply,Pi.sub_apply]
    refine (abs_add_le _ _).trans
      ((add_le_add ((abs_add_le _ _).trans
        (add_le_add ((abs_add_le _ _).trans
          (add_le_add ((abs_add_le _ _).trans (add_le_add
            ((abs_neg _).trans_le (he' 0 (by decide) i h)) (ha' i h))) (hb' i h)))
          (hc' i h))) (hf' i h)).trans_eq ?_)
    ring
  have hrc : HalfCost R (54*(1+4*(L:ℝ))*(p:ℝ)^29) := by
    apply (direct_cost R (by positivity) hr).mono
    rw [hn]
    push_cast
    field_simp
    exact le_rfl
  have heq : M+D+ -A+ -B+ -C+ -F+R = eye := by
    have hh : M+D = eye + E 0 + E 1 + E 2 + E 3 + E 4 := shell_sum S (M+D) hi
    change M+D+ -A+ -B+ -C+ -F+(-E 0+(A-E 1)+(B-E 2)+(C-E 3)+(F-E 4)) = eye
    rw [hh]
    abel
  rw [← heq]
  have h₆ := six_cost _ _ _ _ _ _ _ _ _ _ hm hd ha hb hc hf.neg
  exact (HalfCost.append (by norm_num : (0:ℝ) < 6) h₆ hrc).mono (le_of_eq (by ring))

end CondensedAnalytic.OperatorIdeals.Further
