import CondensedAnalytic.OperatorIdeals.C3Dilute
import CondensedAnalytic.OperatorIdeals.C3Classes

/-! From two layers of partitions and the incidence bounds to an exact real identity. -/
noncomputable section
open Finset
namespace CondensedAnalytic.OperatorIdeals.C3
variable {ι : Type} {p L : ℕ}

theorem six_cost [Fintype ι] (M D A B C R : ι → ι → ℝ) (a b c d : ℝ)
    (hm : HalfCost M a) (hd : HalfCost D b)
    (ha : HalfCost A c) (hb : HalfCost B c) (hc : HalfCost C c) (hr : HalfCost R d) :
    HalfCost (M+D+ -A+ -B+ -C+R) (6*(a+b+3*c+d)) := by
  have h := HalfCost.append (k := 1) (a := a) zero_lt_one
    (by simpa using hm : HalfCost M (1*a)) hd
  have h' := HalfCost.append (by norm_num : (0:ℝ) < 1 + 1) h ha.neg
  have h'' := HalfCost.append (by norm_num : (0:ℝ) < 1 + 1 + 1) h' hb.neg
  have h''' := HalfCost.append (by norm_num : (0:ℝ) < 1 + 1 + 1 + 1) h'' hc.neg
  exact (HalfCost.append (by norm_num : (0:ℝ) < 1 + 1 + 1 + 1 + 1) h''' hr).mono (le_of_eq (by ring))

open scoped Classical
variable [DecidableEq ι]

def eye (i h : ι) : ℝ := if i = h then 1 else 0

def shell (S : ℕ → ι → Finset ι) (M : ι → ι → ℝ) (j : ℕ) (i h : ι) :=
  if i ≠ h ∧ (j = 0 ∨ i ∈ S j h) ∧ (∀ t, j < t → t ≤ 3 → i ∉ S t h) then M i h else 0

theorem shell_sum (S : ℕ → ι → Finset ι) (M : ι → ι → ℝ) (hm : ∀ i, M i i = 1) :
    M = eye + shell S M 0 + shell S M 1 + shell S M 2 + shell S M 3 := by
  funext i h
  by_cases hi : i = h
  · subst h
    simp [eye,shell,hm]
  have h0 : (∀ t, 0 < t → t ≤ 3 → i ∉ S t h) ↔
      i ∉ S 1 h ∧ i ∉ S 2 h ∧ i ∉ S 3 h := by
    constructor
    · exact fun h => ⟨h 1 (by decide) (by decide),h 2 (by decide) (by decide),
        h 3 (by decide) (by decide)⟩
    rintro ⟨h1,h2,h3⟩ t ht ht'
    interval_cases t <;> assumption
  have h1 : (∀ t, 1 < t → t ≤ 3 → i ∉ S t h) ↔ i ∉ S 2 h ∧ i ∉ S 3 h := by
    constructor
    · exact fun h => ⟨h 2 (by decide) (by decide),h 3 (by decide) (by decide)⟩
    rintro ⟨h2,h3⟩ t ht ht'
    interval_cases t <;> assumption
  have h2 : (∀ t, 2 < t → t ≤ 3 → i ∉ S t h) ↔ i ∉ S 3 h := by
    constructor
    · exact fun h => h 3 (by decide) (by decide)
    intro h3 t ht ht'
    interval_cases t
    exact h3
  have h3 : ∀ t, 3 < t → t ≤ 3 → i ∉ S t h := fun _ h h' => (h.not_ge h').elim
  simp only [Pi.add_apply,eye,shell,h0,h1,h2,iff_true_intro h3]
  by_cases e3 : i ∈ S 3 h <;> by_cases e2 : i ∈ S 2 h <;> by_cases e1 : i ∈ S 1 h <;>
    simp [hi,e3,e2,e1]

theorem main_cost [Fintype ι] (hp : 3 ≤ p) (hn : Fintype.card ι = p^13)
    (hl : p^26 * 3^64 < 2^L) (S : ℕ → ι → Finset ι)
    (hs : ∀ j, 1 ≤ j → j ≤ 3 → ∀ h, (S j h).card ≤ 64*p^(13-3*j))
    (M D : ι → ι → ℝ) (hm : HalfCost M (8*(p:ℝ)^21))
    (hd : HalfCost D (4*(p:ℝ)^21)) (hi : ∀ i, (M+D) i i = 1)
    (he : ∀ i h, i ≠ h → ∀ j, j ≤ 3 → (j = 3 ∨ i ∉ S (j+1) h) →
      |(M+D) i h| ≤ 21*(p:ℝ)^j/(p:ℝ)^5) :
    HalfCost (eye (ι := ι)) ((576+756*(L:ℝ))*(p:ℝ)^21) := by
  let E := shell S (M+D)
  have hP : 0 < (p:ℝ) := by exact_mod_cast (by omega : 0 < p)
  have he' (j : ℕ) (hj : j ≤ 3) (i h : ι) : |E j i h| ≤ 21*(p:ℝ)^j/(p:ℝ)^5 := by
    unfold E shell
    split
    · rename_i hk
      exact he i h hk.1 j hj (or_iff_not_imp_left.mpr fun hne =>
        hk.2.2 (j+1) (by omega) (by omega))
    rw [abs_zero]
    positivity
  have hrepair (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 3) :=
    repair hp hj hj' hn hl (S j) (hs j hj hj') (E j) (fun i h hh => by
      simp [E,shell,hh,show j ≠ 0 by omega]) (he' j hj')
  obtain ⟨A,ha,ha'⟩ := hrepair 1 (by decide) (by decide)
  obtain ⟨B,hb,hb'⟩ := hrepair 2 (by decide) (by decide)
  obtain ⟨C,hc,hc'⟩ := hrepair 3 (by decide) (by decide)
  let R := -E 0 + (A-E 1) + (B-E 2) + (C-E 3)
  have hr (i h) : |R i h| ≤ 21*(1+3*(L:ℝ))/(p:ℝ)^5 := by
    simp only [R,Pi.add_apply,Pi.neg_apply,Pi.sub_apply]
    refine (abs_add_le _ _).trans
      ((add_le_add ((abs_add_le _ _).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add
          ((abs_neg _).trans_le (he' 0 (by decide) i h)) (ha' i h))) (hb' i h)))
        (hc' i h)).trans_eq ?_)
    ring
  have hrc : HalfCost R (21*(1+3*(L:ℝ))*(p:ℝ)^21) := by
    apply (direct_cost R (by positivity) hr).mono
    rw [hn]
    push_cast
    field_simp
    exact le_rfl
  have heq : M+D+ -A+ -B+ -C+R = eye := by
    have hh : M+D = eye + E 0 + E 1 + E 2 + E 3 := shell_sum S (M+D) hi
    change M+D+ -A+ -B+ -C+(-E 0+(A-E 1)+(B-E 2)+(C-E 3)) = eye
    rw [hh]
    abel
  rw [← heq]
  exact (six_cost _ _ _ _ _ _ _ _ _ _ hm hd ha hb hc hrc).mono (le_of_eq (by ring))

end CondensedAnalytic.OperatorIdeals.C3
