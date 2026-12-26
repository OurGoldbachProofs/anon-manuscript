import GraphMatroidZenithCore.LatinRename
import GraphMatroidZenithCore.LatinSingle

/-! Genuine disjoint boards and the full determinant coefficient. -/

noncomputable section
namespace GraphMatroidZenith

open Finset MvPolynomial

abbrev LatinBoard (ι : Type*) := (ι × ι) →₀ ℕ

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def latinJ (ι : Type*) [Fintype ι] : LatinBoard ι :=
  Finsupp.equivFunOnFinite.symm (fun _ => 1)

omit [DecidableEq ι] in
theorem latinJ_apply (e : ι × ι) : latinJ ι e = 1 := by
  unfold latinJ
  simp

abbrev LatinTriple (ι : Type*) := LatinBoard ι × LatinBoard ι × LatinBoard ι

def latinFiber (y : LatinBoard ι × LatinBoard ι) : Finset (LatinTriple ι) :=
  (antidiagonal y.2).map ⟨fun z => (y.1,z),fun _ _ h => (Prod.mk.inj h).2⟩

def latinAll (ι : Type*) [Fintype ι] [DecidableEq ι] : Finset (LatinTriple ι) :=
  (antidiagonal (latinJ ι)).biUnion latinFiber

theorem latinAll_mem (x : LatinTriple ι) :
    x ∈ latinAll ι ↔ x.1 + (x.2.1 + x.2.2) = latinJ ι := by
  rcases x with ⟨d,e,f⟩
  simp [latinAll, latinFiber, mem_antidiagonal, eq_comm]
  constructor
  · rintro ⟨a,u,v,h,h'⟩
    cases h'
    exact h
  · exact fun h => ⟨d,e,f,h,rfl⟩

theorem latinPower_sum (p m : ℕ) :
    latinPower ℤ (2*p + m) (latinJ ι) =
      ∑ x ∈ latinAll ι, latinPower ℤ p x.1 * latinPower ℤ p x.2.1 * latinPower ℤ m x.2.2 := by
  have hd : (↑(antidiagonal (latinJ ι)) : Set (LatinBoard ι × LatinBoard ι)).PairwiseDisjoint latinFiber := by
    intro x hx y hy hxy
    rw [mem_coe, mem_antidiagonal] at hx hy
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨u,_,rfl⟩ := mem_map.mp ha
    obtain ⟨v,_,h⟩ := mem_map.mp hb
    have e : y.1 = x.1 := (Prod.mk.inj h).1
    rw [e] at hy
    exact hxy (Prod.ext e.symm (add_left_cancel (hx.trans hy.symm)))
  unfold latinAll latinPower
  rw [two_mul, add_assoc, pow_add, pow_add, MvPolynomial.coeff_mul, sum_biUnion hd]
  apply sum_congr rfl
  intro x _
  rw [MvPolynomial.coeff_mul, latinFiber, sum_map, Finset.mul_sum]
  exact sum_congr rfl (fun z _ => (mul_assoc _ _ _).symm)

omit [DecidableEq ι] in
theorem latinTriple_small {a b c : LatinBoard ι} (h : a + (b+c) = latinJ ι)
    (e : ι × ι) : a e + b e + c e = 1 := by
  rw [add_assoc]
  change (a + (b+c)) e = 1
  rw [h, latinJ_apply]

theorem latinPower_regular {k : ℕ} {d : LatinBoard ι} (hd : ∀ e, d e ≤ 1)
    (h : latinPower ℤ k d ≠ 0) : LatinRegular k d := by
  induction k generalizing d with
  | zero =>
    by_cases he : d = 0
    · subst d
      exact ⟨hd, by simp, by simp⟩
    simp [latinPower, coeff_one, Ne.symm he] at h
  | succ k ih =>
    unfold latinPower at h
    rw [pow_succ, latinPerm_det, Finset.mul_sum, coeff_sum] at h
    obtain ⟨σ,_,hs⟩ := exists_ne_zero_of_sum_ne_zero h
    rw [coeff_mul_monomial'] at hs
    split at hs
    next hle =>
      have hsub : ∀ e, (d - latinPerm σ) e ≤ 1 := by
        intro e
        rw [Finsupp.tsub_apply]
        exact (Nat.sub_le _ _).trans (hd e)
      rw [← latinPerm_det] at hs
      have hi := ih hsub (left_ne_zero_of_mul hs)
      refine ⟨hd,?_,?_⟩
      · intro i
        have ht := hi.row i
        simp only [Finsupp.tsub_apply] at ht
        rw [sum_tsub_distrib _ fun j _ => hle (i,j)] at ht
        have hu : ∑ j, latinPerm σ (i,j) = 1 := by
          simp [latinPerm_apply, ← Equiv.eq_symm_apply]
        have hv := sum_le_sum (s := univ) fun j _ => hle (i,j)
        rw [hu] at ht hv
        omega
      · intro j
        have ht := hi.col j
        simp only [Finsupp.tsub_apply] at ht
        rw [sum_tsub_distrib _ fun i _ => hle (i,j)] at ht
        have hu : ∑ i, latinPerm σ (i,j) = 1 := by simp [latinPerm_apply]
        have hv := sum_le_sum (s := univ) fun i _ => hle (i,j)
        rw [hu] at ht hv
        omega
    next => exact (hs rfl).elim

def latinShift (r c : Equiv.Perm ι) (x : LatinTriple ι) : LatinTriple ι :=
  (latinRename r c x.1,latinRename r c x.2.1,latinRename r c x.2.2)

theorem latinShift_mem (r c : Equiv.Perm ι) (x : LatinTriple ι)
    (hx : x ∈ latinAll ι) : latinShift r c x ∈ latinAll ι := by
  rw [latinAll_mem] at hx ⊢
  ext ⟨i,j⟩
  simp only [latinShift, Finsupp.add_apply, latinRename_apply, latinJ_apply, ← add_assoc]
  exact latinTriple_small hx _

omit [DecidableEq ι] in
theorem latinRegular_rename {k : ℕ} (r c : Equiv.Perm ι) {d : LatinBoard ι}
    (h : LatinRegular k d) : LatinRegular k (latinRename r c d) := by
  refine ⟨fun ⟨_,_⟩ => h.simple _,?_,?_⟩
  · intro i
    exact (Equiv.sum_comp c.symm (fun j => d (r.symm i,j))).trans (h.row _)
  · intro j
    exact (Equiv.sum_comp r.symm (fun i => d (i,c.symm j))).trans (h.col _)

omit [DecidableEq ι] in
theorem latinRegular_rename_iff (q : ℕ) (r c : Equiv.Perm ι) (D : LatinBoard ι) :
    LatinRegular q (latinRename r c D) ↔ LatinRegular q D := by
  refine ⟨fun h => ?_,latinRegular_rename r c⟩
  have h' : latinRename r.symm c.symm (latinRename r c D) = D := by
    ext ⟨i,j⟩
    simp [latinRename_apply]
  rw [← h']
  exact latinRegular_rename _ _ h

end GraphMatroidZenith
